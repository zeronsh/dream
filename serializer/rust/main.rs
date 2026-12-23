use miniserde::{json, Deserialize, Serialize};
use std::time::Instant;
#[derive(PartialEq, Debug, Serialize, Deserialize)]
struct Row { id: u64, name: String, score: f64, tags: Vec<String>, on: bool, next: Option<u32>, at: Place }
#[derive(PartialEq, Debug, Serialize, Deserialize)]
struct Place { x: i64, y: i64 }
fn timed(name: &str, mut body: impl FnMut()) {
    let mut best = f64::MAX;
    for _ in 0..9 { let t = Instant::now(); body(); best = best.min(t.elapsed().as_nanos() as f64); }
    println!("{name}: {:.2} ms", best / 1e6);
}
fn main() {
    let text = std::fs::read_to_string("rows.json").unwrap();
    println!("{} bytes", text.len());
    let rows: Vec<Row> = json::from_str(&text).unwrap();
    timed("read rows", || assert_eq!(json::from_str::<Vec<Row>>(&text).unwrap().len(), 20000));
    timed("write rows", || assert!(json::to_string(&rows).len() > 0));
    let value: json::Value = json::from_str(&text).unwrap();
    timed("read a value", || assert!(matches!(json::from_str::<json::Value>(&text).unwrap(), json::Value::Array(_))));
    timed("write a value", || assert!(json::to_string(&value).len() > 0));
}
