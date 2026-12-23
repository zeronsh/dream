use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};

#[inline(never)]
fn compute(rounds: u32) -> u64 {
    let mut x = rounds as u64 | 1;
    for _ in 0..rounds {
        x = (x ^ x >> 29).wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    }
    std::hint::black_box(x)
}

async fn answer(mut c: TcpStream) -> std::io::Result<()> {
    c.set_nodelay(true)?;
    let mut block = [0u8; 8];
    loop {
        c.read_exact(&mut block).await?;
        assert!(compute(u32::from_le_bytes(block[..4].try_into().unwrap())) != 0);
        c.write_all(&block).await?;
    }
}

fn main() {
    let cores = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(4);
    let run = tokio::runtime::Builder::new_multi_thread().worker_threads(cores).enable_all().build().unwrap();
    run.block_on(async {
        let l = TcpListener::bind("127.0.0.1:4710").await.unwrap();
        tokio::spawn(async move {
            loop {
                let (c, _) = l.accept().await.unwrap();
                tokio::spawn(answer(c));
            }
        })
        .await
        .unwrap();
    });
}
