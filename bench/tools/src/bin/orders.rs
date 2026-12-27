use serde::{Deserialize, Serialize};
use std::borrow::Cow;

#[derive(Serialize, Deserialize)]
struct Order<'a> {
    id: u64,
    #[serde(borrow)]
    customer: Cow<'a, str>,
    #[serde(borrow)]
    email: Cow<'a, str>,
    paid: bool,
    #[serde(borrow)]
    note: Option<Cow<'a, str>>,
    #[serde(borrow)]
    address: Address<'a>,
    #[serde(borrow)]
    items: Vec<Item<'a>>,
}

#[derive(Serialize, Deserialize)]
struct Address<'a> {
    #[serde(borrow)]
    street: Cow<'a, str>,
    #[serde(borrow)]
    town: Cow<'a, str>,
    x: f64,
    y: f64,
}

#[derive(Serialize, Deserialize)]
struct Item<'a> {
    #[serde(borrow)]
    sku: Cow<'a, str>,
    #[serde(borrow)]
    name: Cow<'a, str>,
    amount: u32,
    price: f64,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<String> = std::env::args().collect();
    let text = std::fs::read_to_string(&args[1])?;
    let mut orders: Vec<Order> = serde_json::from_str(&text)?;
    let (mut open, mut sold) = (0.0, 0u64);
    for order in &mut orders {
        for item in &order.items {
            sold += item.amount as u64;
            if !order.paid {
                open += item.amount as f64 * item.price;
            }
        }
        order.paid = true;
    }
    let written = serde_json::to_string(&orders)?;
    std::fs::write(&args[2], &written)?;
    println!("{} orders, {sold} sold, {open:.2} open, {} bytes", orders.len(), written.len());
    Ok(())
}
