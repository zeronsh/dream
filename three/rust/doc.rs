use std::cell::RefCell;
use std::rc::{Rc, Weak};

struct Node {
    #[allow(dead_code)]
    tag: String,
    text: String,
    parent: RefCell<Weak<Node>>,
    children: RefCell<Vec<Rc<Node>>>,
}

impl Node {
    fn create(tag: &str, text: String) -> Rc<Node> {
        Rc::new(Node { tag: tag.to_string(), text, parent: RefCell::new(Weak::new()), children: RefCell::new(vec![]) })
    }
    fn detach(self: &Rc<Node>) {
        let parent = self.parent.replace(Weak::new());
        if let Some(p) = parent.upgrade() {
            p.children.borrow_mut().retain(|c| !Rc::ptr_eq(c, self));
        }
    }
    fn append(self: &Rc<Node>, child: &Rc<Node>) {
        child.detach();
        self.children.borrow_mut().push(child.clone());
        *child.parent.borrow_mut() = Rc::downgrade(self);
    }
    fn depth(&self) -> usize {
        let mut n = 0;
        let mut at = self.parent.borrow().upgrade();
        while let Some(p) = at {
            n += 1;
            at = p.parent.borrow().upgrade();
        }
        n
    }
    fn text_len(&self) -> usize {
        self.text.len() + self.children.borrow().iter().map(|c| c.text_len()).sum::<usize>()
    }
    fn count(&self) -> usize {
        1 + self.children.borrow().iter().map(|c| c.count()).sum::<usize>()
    }
}

fn main() {
    let root = Node::create("root", String::new());
    let mut all = vec![root.clone()];
    let mut seed: u64 = 1;
    for i in 0..200_000 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let parent = all[(seed >> 33) as usize % all.len()].clone();
        let node = Node::create("div", format!("node {i}"));
        parent.append(&node);
        all.push(node);
    }
    let mut deep = 0usize;
    for _ in 0..5 {
        for i in 1..20_000 {
            let (a, b) = (&all[i * 7], &all[i * 3]);
            let mut up = Some(b.clone());
            let mut inside = false;
            while let Some(x) = up {
                if Rc::ptr_eq(&x, a) {
                    inside = true;
                    break;
                }
                up = x.parent.borrow().upgrade();
            }
            if !inside {
                b.append(a);
            }
        }
        for n in &all {
            deep += n.depth();
        }
        deep += root.text_len();
    }
    all[5].detach();
    println!("{deep} {} {}", root.count(), root.text_len());
}
