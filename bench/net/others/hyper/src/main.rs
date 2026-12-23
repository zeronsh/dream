use std::{convert::Infallible, fs::File, io::BufReader, sync::Arc};

use bytes::Bytes;
use http_body_util::{BodyExt, Full};
use hyper::{Request, Response, body::Incoming, header, server::conn, service::service_fn};
use hyper_util::rt::{TokioExecutor, TokioIo};
use tokio::net::{TcpListener, TcpStream};

#[derive(serde::Serialize)]
struct Message {
    message: &'static str,
}

thread_local! {
    static BLOCKS: [Bytes; 3] = [1024, 65536, 1048576].map(|n| Bytes::from(vec![b'x'; n]));
}

async fn answer(request: Request<Incoming>) -> Result<Response<Full<Bytes>>, Infallible> {
    let (kind, body) = match request.uri().path() {
        "/plaintext" => ("text/plain", Bytes::from_static(b"Hello, World!")),
        "/json" => ("application/json", serde_json::to_vec(&Message { message: "Hello, World!" }).unwrap().into()),
        "/bytes/1024" => ("application/octet-stream", BLOCKS.with(|b| b[0].clone())),
        "/bytes/65536" => ("application/octet-stream", BLOCKS.with(|b| b[1].clone())),
        "/bytes/1048576" => ("application/octet-stream", BLOCKS.with(|b| b[2].clone())),
        "/upload" => {
            let body = request.into_body().collect().await.unwrap().to_bytes();
            ("text/plain", body.len().to_string().into())
        }
        _ => return Ok(Response::builder().status(404).body(Full::default()).unwrap()),
    };
    let mut response = Response::new(Full::new(body));
    response.headers_mut().insert(header::CONTENT_TYPE, header::HeaderValue::from_static(kind));
    Ok(response)
}

async fn plain(listener: TcpListener) {
    loop {
        let (stream, _): (TcpStream, _) = listener.accept().await.unwrap();
        stream.set_nodelay(true).unwrap();
        tokio::task::spawn_local(async move {
            let _ = conn::http1::Builder::new().pipeline_flush(true).serve_connection(TokioIo::new(stream), service_fn(answer)).await;
        });
    }
}

async fn secure(listener: TcpListener, root: String) {
    let read = |name: &str| BufReader::new(File::open(format!("{root}/{name}")).unwrap());
    let chain = rustls_pemfile::certs(&mut read("cert.pem")).map(|c| c.unwrap()).collect();
    let key = rustls_pemfile::private_key(&mut read("key.pem")).unwrap().unwrap();
    let mut config = rustls::ServerConfig::builder().with_no_client_auth().with_single_cert(chain, key).unwrap();
    config.alpn_protocols = vec![b"h2".to_vec(), b"http/1.1".to_vec()];
    let acceptor = tokio_rustls::TlsAcceptor::from(Arc::new(config));
    loop {
        let (stream, _) = listener.accept().await.unwrap();
        stream.set_nodelay(true).unwrap();
        let acceptor = acceptor.clone();
        tokio::task::spawn_local(async move {
            let Ok(stream) = acceptor.accept(stream).await else { return };
            if stream.get_ref().1.alpn_protocol() == Some(b"h2") {
                let _ = conn::http2::Builder::new(TokioExecutor::new()).serve_connection(TokioIo::new(stream), service_fn(answer)).await;
            } else {
                let _ = conn::http1::Builder::new().serve_connection(TokioIo::new(stream), service_fn(answer)).await;
            }
        });
    }
}

#[tokio::main(flavor = "current_thread")]
async fn main() {
    let args: Vec<String> = std::env::args().collect();
    let listen = |port: &str| {
        let socket = tokio::net::TcpSocket::new_v4().unwrap();
        socket.set_reuseaddr(true).unwrap();
        socket.bind(format!("127.0.0.1:{port}").parse().unwrap()).unwrap();
        socket.listen(8192).unwrap()
    };
    let (first, second) = (listen(&args[1]), listen(&args[2]));
    let local = tokio::task::LocalSet::new();
    local.spawn_local(secure(second, args[3].clone()));
    local.run_until(plain(first)).await;
}
