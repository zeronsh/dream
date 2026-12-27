use axum::{Json, Router, extract::Path, routing::get};
use serde::Serialize;

#[derive(Serialize)]
struct User {
    id: u64,
    name: String,
    tags: [&'static str; 2],
}

async fn user(Path(id): Path<u64>) -> Json<User> {
    Json(User { id, name: format!("user {id}"), tags: ["new", "paid"] })
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().unwrap()).collect();
    let mut builder = if args[1] == 1 { tokio::runtime::Builder::new_current_thread() } else { tokio::runtime::Builder::new_multi_thread() };
    if args[1] > 1 {
        builder.worker_threads(args[1]);
    }
    builder.enable_all().build().unwrap().block_on(async {
        let listener = tokio::net::TcpListener::bind(("127.0.0.1", args[0] as u16)).await.unwrap();
        axum::serve(listener, Router::new().route("/users/{id}", get(user))).await.unwrap();
    });
}
