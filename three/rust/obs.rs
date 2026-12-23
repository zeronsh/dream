use std::cell::RefCell;
use std::rc::Rc;

struct Event { #[allow(dead_code)] kind: u32, value: i64 }
type Listener<S> = Rc<RefCell<dyn FnMut(&mut Bus<S>, &mut S, &Event)>>;
struct Bus<S> { listeners: Vec<(u64, Listener<S>)>, next: u64 }
impl<S> Bus<S> {
    fn listen(&mut self, f: impl FnMut(&mut Bus<S>, &mut S, &Event) + 'static) -> u64 {
        self.next += 1;
        self.listeners.push((self.next, Rc::new(RefCell::new(f))));
        self.next
    }
    fn silence(&mut self, id: u64) { self.listeners.retain(|l| l.0 != id); }
    fn emit(&mut self, state: &mut S, e: &Event) {
        for (id, f) in self.listeners.clone() {
            if self.listeners.iter().any(|l| l.0 == id) { (f.borrow_mut())(self, state, e); }
        }
    }
}
struct App { total: i64, me: Option<u64> }
fn main() {
    let mut bus: Bus<App> = Bus { listeners: vec![], next: 0 };
    let mut app = App { total: 0, me: None };
    for k in 0..20 { bus.listen(move |_, app, e| app.total += e.value + k); }
    app.me = Some(bus.listen(|bus, app, e| {
        app.total += 100;
        if e.value > 5 { if let Some(k) = app.me { bus.silence(k); } }
    }));
    for i in 0..1_000_000 { bus.emit(&mut app, &Event { kind: 1, value: i % 10 }); }
    println!("{}", app.total);
}
