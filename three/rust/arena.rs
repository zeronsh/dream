struct Node<'a> { left: Option<&'a Node<'a>>, right: Option<&'a Node<'a>>, n: i64 }
struct Arena { chunks: std::cell::RefCell<Vec<Vec<Node<'static>>>> }
impl Arena {
    fn alloc<'a>(&'a self, n: Node<'a>) -> &'a Node<'a> {
        let mut c = self.chunks.borrow_mut();
        if c.last().map_or(true, |l| l.len() == l.capacity()) { c.push(Vec::with_capacity(4096)); }
        let l = c.last_mut().unwrap();
        unsafe {
            l.push(std::mem::transmute::<Node<'a>, Node<'static>>(n));
            &*(l.last().unwrap() as *const Node<'static> as *const Node<'a>)
        }
    }
}
fn make<'a>(a: &'a Arena, d: i64) -> &'a Node<'a> {
    if d == 0 { return a.alloc(Node { left: None, right: None, n: 1 }); }
    a.alloc(Node { left: Some(make(a, d - 1)), right: Some(make(a, d - 1)), n: d })
}
fn sum(t: &Node) -> i64 { t.n + t.left.map_or(0, sum) + t.right.map_or(0, sum) }
fn main() {
    let mut all = 0;
    for _ in 0..20 { let a = Arena { chunks: Default::default() }; all += sum(make(&a, 18)); }
    println!("{all}");
}
