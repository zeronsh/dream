use bytes::Bytes;
use fastwebsockets::{upgrade, OpCode};
use http_body_util::Empty;
use hyper::{body::Incoming, server::conn::http1, service::service_fn, Request, Response};
async fn talk(fut: upgrade::UpgradeFut) -> Result<(), fastwebsockets::WebSocketError> {
    let mut ws = fastwebsockets::FragmentCollector::new(fut.await?);
    loop {
        let frame = ws.read_frame().await?;
        match frame.opcode {
            OpCode::Close => break,
            OpCode::Text | OpCode::Binary => ws.write_frame(frame).await?,
            _ => {}
        }
    }
    Ok(())
}
async fn up(
    mut r: Request<Incoming>,
) -> Result<Response<Empty<Bytes>>, fastwebsockets::WebSocketError> {
    if !upgrade::is_upgrade_request(&r) {
        return Ok(Response::new(Empty::new()));
    }
    let (response, fut) = upgrade::upgrade(&mut r)?;
    tokio::task::spawn(async move {
        let _ = talk(fut).await;
    });
    Ok(response)
}
#[tokio::main(flavor = "current_thread")]
async fn main() {
    let port: u16 = std::env::args().nth(1).unwrap().parse().unwrap();
    let l = tokio::net::TcpListener::bind(("127.0.0.1", port))
        .await
        .unwrap();
    loop {
        let (s, _) = l.accept().await.unwrap();
        let _ = s.set_nodelay(true);
        tokio::spawn(async move {
            let _ = http1::Builder::new()
                .serve_connection(hyper_util::rt::TokioIo::new(s), service_fn(up))
                .with_upgrades()
                .await;
        });
    }
}
