use serde_json::Value;

fn count(value: &Value) -> usize {
    match value {
        Value::Array(all) => 1 + all.iter().map(count).sum::<usize>(),
        Value::Object(all) => 1 + all.values().map(count).sum::<usize>(),
        _ => 1,
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let text = std::fs::read_to_string(&args[1])?;
    let value: Value = serde_json::from_str(&text)?;
    let written = serde_json::to_string(&value)?;
    std::fs::write(&args[2], &written)?;
    println!("{} values, {} bytes", count(&value), written.len());
    Ok(())
}
