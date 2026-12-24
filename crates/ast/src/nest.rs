use crate::join::{all_enums, all_ids, all_leaves, all_lists, all_structs};
use crate::*;

#[derive(Clone, Copy)]
enum Node {
    Item(ItemId),
    Expr(ExprId),
    Pat(PatId),
    Ty(TyId),
}

trait Parts {
    fn parts(self, a: &Ast, out: &mut Vec<Node>);
}

macro_rules! ids {
    (ItemId $items:ident ExprId $exprs:ident PatId $pats:ident TyId $tys:ident) => {
        ids!(ItemId Item, ExprId Expr, PatId Pat, TyId Ty);
    };
    ($($t:ident $node:ident),*) => {$(
        impl Parts for $t {
            fn parts(self, _: &Ast, out: &mut Vec<Node>) {
                if self.is_some() {
                    out.push(Node::$node(self));
                }
            }
        }
    )*};
}
all_ids!(ids);

macro_rules! lists {
    ($($t:ident $arena:ident)*) => {$(
        impl Parts for List<$t> {
            fn parts(self, a: &Ast, out: &mut Vec<Node>) {
                a.$arena[self].iter().for_each(|x| x.parts(a, out));
            }
        }
    )*};
}
all_lists!(lists);

macro_rules! leaves {
    ($($t:ty)*) => {$(
        impl Parts for $t {
            fn parts(self, _: &Ast, _: &mut Vec<Node>) {}
        }
    )*};
}
all_leaves!(leaves);
leaves!(TokenRange);

impl<T: Parts> Parts for Option<T> {
    fn parts(self, a: &Ast, out: &mut Vec<Node>) {
        if let Some(x) = self {
            x.parts(a, out);
        }
    }
}

macro_rules! structs {
    ($($t:ident { $($f:ident),* })*) => {$(
        impl Parts for $t {
            fn parts(self, a: &Ast, out: &mut Vec<Node>) {
                $(self.$f.parts(a, out);)*
            }
        }
    )*};
}
all_structs!(structs);

macro_rules! enums {
    ($($t:ident { $($unit:ident)* } { $($tuple:ident($($x:ident),*))* } { $($record:ident { $($f:ident),* })* })*) => {$(
        impl Parts for $t {
            fn parts(self, a: &Ast, out: &mut Vec<Node>) {
                match self {
                    $($t::$unit => {})*
                    $($t::$tuple($($x),*) => { $($x.parts(a, out);)* })*
                    $($t::$record { $($f),* } => { $($f.parts(a, out);)* })*
                }
            }
        }
    )*};
}
all_enums!(enums);

impl Ast {
    pub fn nested(&self, is_wanted: impl Fn(ExprId) -> bool) -> Vec<(ExprId, ExprId)> {
        let mut found = vec![];
        let mut open: Vec<(Node, ExprId)> = self.root.iter().rev().map(|i| (Node::Item(*i), ExprId::NONE)).collect();
        let mut parts = vec![];
        while let Some((node, mut around)) = open.pop() {
            match node {
                Node::Item(i) => self.items[i].parts(self, &mut parts),
                Node::Expr(e) => {
                    if is_wanted(e) {
                        found.push((e, around));
                        around = e;
                    }
                    self.exprs[e].parts(self, &mut parts);
                }
                Node::Pat(p) => self.pats[p].parts(self, &mut parts),
                Node::Ty(t) => self.tys[t].parts(self, &mut parts),
            }
            open.extend(parts.drain(..).rev().map(|n| (n, around)));
        }
        found
    }
}
