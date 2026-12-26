import re

from kinds_parts import inner, parts, whole

LISTS = {"": "", "L": "var l: Vec<TT> = [#1, #2, #3]; ", "B": "var p1 = #1; var p2 = #2; var p3 = #3; var l: Vec<mut TT> = []; l.push(mut p1); l.push(mut p2); l.push(mut p3); "}
TYPES = {
    "[usize]": ("many<usize>(n)", "ids(x)"),
    "[u8]": ("many<u8>(n)", "ids(x)"),
    "[String]": ("many<String>(n)", "ids(x)"),
    "[view String]": ("{ let v: Vec<view String> = [lent<String>(n), lent<String>(n)]; v.leak() }", "same(x[0].id(), x[1].id())"),
    "[[usize]]": ("many<[usize]>(n)", "ids(x)"),
    "str": ("NAMES[n]", "name_of(x)"),
    "view Heavy": ("lent<Heavy>(n)", "x.id()"),
    "view Handle": ("handle(n)", "number(x)"),
    "view String": ("lent<String>(n)", "name_of(x)"),
    "view [String; 3]": ("lent<[String; 3]>(n)", "x.id()"),
    "view Vec<usize>": ("lent<Vec<usize>>(n)", "x.id()"),
    "view any Area": ("lent<(any Area)>(n)", "x.area()"),
    "Option<[usize]>": ("if n == 3 { None } else { Some(many<usize>(n)) }", "if x is Some(s) { ids(s) } else { 3 }"),
    "([usize], u8)": ("(many<usize>(n), n as u8)", "same(ids(x.0), x.1 as usize)"),
    "(view Heavy, u8)": ("(lent<Heavy>(n), n as u8)", "same(x.0.id(), x.1 as usize)"),
    "Option<view Heavy>": ("if n == 3 { None } else { Some(lent<Heavy>(n)) }", "if x is Some(s) { s.id() } else { 3 }"),
    "Slice": ("Slice.mk(n)", "x.id()"),
    "Heavy": ("Heavy.mk(n)", "x.id()"),
    "String": ("String.mk(n)", "x.id()"),
    "usize": ("n", "x"),
    "[usize; 3]": ("[n; 3]", "ids(x[..])"),
    "Vec<[usize]>": ("[many<usize>(n), many<usize>(n)]", "same(ids(x[0]), ids(x[1]))"),
    "Box<view Heavy>": ("Box.new(lent<Heavy>(n))", "x.contents().id()"),
    "Box<[usize]>": ("Box.new(many<usize>(n))", "ids(x.contents())"),
    "(any Area)": ("if n % 2 == 0 { Sq { n } } else { Tx { s: NAMES[n].to_string(), k: n as u8, more: [n; 4] } }", "x.area()"),
    "static fn() -> usize": ("[f0, f1, f2, f3, f4, f5, f6, f7, f8, f9][n]", "x()"),
    "Simd<u8, 32>": ("Simd.splat(n as u8)", "same(x.lane(0) as usize, x.lane(31) as usize)"),
}
FORMS = [
    ("L", "for mut x in mut l { x = #4 }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["4 4 4 3"], {}),
    ("L", "for mut x in mut l.iter_mut() { x = #4 }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["4 4 4 3"], {"slices": "E0507"}),
    ("L", "for (i, mut x) in mut l.iter_mut().enumerate() { if i == 1 { x = #5 } }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["1 5 3 3"], {"slices": "E0507"}),
    ("L", "let c: Vec<mut TT> = l.iter_mut().collect(); P(c.len, ID(c[0]), ID(c[1]), ID(c[2]));", ["3 1 2 3"], {"slices": "E0507", "(any Area)": "E0200"}),
    ("L", "var c: Vec<mut TT> = l.iter_mut().collect(); c[1] = #6; P(ID(c[0]), ID(c[1]), ID(c[2]));", ["1 6 3"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("L", "let c: Vec<view TT> = l.iter().collect(); P(c.len, ID(c[0]), ID(c[1]), ID(c[2]));", ["3 1 2 3"], {}),
    ("L", "let c: Vec<TT> = l.into_iter().collect(); P(c.len, ID(c[0]), ID(c[1]), ID(c[2]));", ["3 1 2 3"], {}),
    ("L", "let c: Vec<usize> = l.iter_mut().map(|x| ID(x)).collect(); P(c[0], c[1], c[2]);", ["1 2 3"], {"slices": "E0507"}),
    ("L", "let k: Vec<TT> = [#4, #5]; for (a, b) in l.iter().zip(k.iter()) { P(ID(a), ID(b)) }", ["1 4", "2 5"], {}),
    ("L", "let k: Vec<TT> = [#4, #5]; for (mut a, b) in mut l.iter_mut().zip(k.into_iter()) { a = move b }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["4 5 3 3"], {"slices": "E0507", "view any Area": "E0502", "(any Area)": "E0502"}),
    ("L", "var k: Vec<TT> = [#4, #5]; for (mut a, mut b) in mut l.iter_mut().zip(k.iter_mut()) { swap(mut a, mut b) }; P(ID(l[0]), ID(l[1]), ID(l[2]), ID(k[0]), ID(k[1]));", ["4 5 3 1 2"], {"slices": "E0507", "view any Area": "E0502", "(any Area)": "E0502"}),
    ("L", "l[1] = #7; swap(mut l[0], mut l[2]); let o = replace(mut l[1], #8); P(ID(l[0]), ID(l[1]), ID(l[2]), ID(o));", ["3 8 1 7"], {"slices": "E0507"}),
    ("L", "l.swap(0, 2); l.insert(1, #4); let o = l.remove(0); l.reverse(); P(ID(o), ID(l[0]), ID(l[1]), ID(l[2]));", ["3 1 2 4"], {}),
    ("L", "if l.first_mut() is Some(mut x) { x = #5 }; if l.at_mut(2) is Some(mut x) { x = #6 }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["5 2 6 3"], {"slices": "E0507"}),
    ("L", "l.sort_by(|a, b| ID(b).cmp(ID(a))); P(ID(l[0]) >= ID(l[1]) && ID(l[1]) >= ID(l[2]), l.len);", ["1 3"], {}),
    ("L", "l.retain(|x| ID(x) != ID(#2)); P(l.len, ID(l[0]), ID(l[l.len - 1]));", ["2 1 3"], {}),
    ("L", "let s = l.iter().map(|x| ID(x)).fold(0usize, |a, x| a * 10 + x); P(s);", ["123"], {}),
    ("L", "for x in l.iter().filter(|x| ID(x) == ID(#3)) { P(ID(x)) }", ["3"], {}),
    ("L", "let p = l.pop(); if p is Some(x) { P(ID(x), l.len) }", ["3 2"], {}),
    ("L", "if l.split_first() is Some((a, rest)) { P(ID(a), rest.len, ID(rest[1])) }", ["1 2 3"], {}),
    ("L", "let (a, b) = l.split_at(1); P(a.len, b.len, ID(a[0]), ID(b[0]), ID(b[1]));", ["1 2 1 2 3"], {}),
    ("L", "if true { let (mut a, mut b) = l.split_at_mut(1); swap(mut a[0], mut b[1]) }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["3 2 1 3"], {"slices": "E0507"}),
    ("L", "if true { let (mut a, mut b) = l.split_at_mut(1); a[0] = #4; b[0] = #5; P(ID(a[0]), ID(b[1]), a.len, b.len) }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["4 3 1 2", "4 5 3 3"], {}),
    ("L", "l.split_change(1, |mut a, mut b| { swap(mut a[0], mut b[1]) }); P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["3 2 1 3"], {"slices": "E0507", "strict": "E0503 E0502"}),
    ("L", "let parts: (mut [TT], mut [TT]) = l.split_at_mut(2); P(parts.0.len, parts.1.len, ID(parts.0[1]), ID(parts.1[0]));", ["2 1 2 3"], {}),
    ("L", "let all: Vec<[TT]> = l.chunks(2).collect(); P(all.len, all[0].len, all[1].len, ID(all[0][1]), ID(all[1][0]));", ["2 2 1 2 3"], {}),
    ("L", "for w in l.windows(2) { P(w.len, ID(w[0]), ID(w[1])) }", ["2 1 2", "2 2 3"], {}),
    ("L", "for (a, b) in l.chunks(1).zip(l[1..].chunks(1)) { P(a.len, ID(a[0]), b.len, ID(b[0])) }", ["1 1 1 2", "1 2 1 3"], {}),
    ("L", "let f = |mut a: [TT]| { a[0] = #9 }; f(mut l[1..]); P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["1 9 3 3"], {}),
    ("L", "let f = |mut a: TT| { a = #9 }; f(mut l[1]); P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["1 9 3 3"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("L", "let f = |a: [TT]| ID(a[0]); P(f(l[1..]), f(l));", ["2 1"], {}),
    ("L", "put(mut l[1], #4); let o = trade(mut l[2], #5); turn(mut l[0], mut l[1]); P(ID(l[0]), ID(l[1]), ID(l[2]), ID(o));", ["4 1 5 3"], {"slices": "E0507"}),
    ("L", "at(mut l, 1) = #4; with(mut l[2], |mut x| x = #5); P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["1 4 5 3"], {"slices": "E0208", "(any Area)": "E0208"}),
    ("L", "var it = l.iter_mut(); if it.next() is Some(mut x) { x = #6 }; if it.next() is Some(x) { P(ID(x)) }", ["2"], {"slices": "E0507"}),
    ("L", "var it = l.iter(); let a = it.next(); let b = it.next(); if a is Some(x) && b is Some(y) { P(ID(x), ID(y)) }", ["1 2"], {}),
    ("", "var m: Map<usize, TT> = Map.new(); m.insert(1, #1); m.insert(2, #2); if m.insert(1, #3) is Some(x) { P(ID(x)) }; if m.get(1) is Some(x) { P(ID(x)) }", ["1", "3"], {}),
    ("", "var m: Map<usize, TT> = Map.new(); m.insert(1, #1); m.insert(2, #2); if m.get_mut(1) is Some(mut x) { x = #4 }; for x in m.values() { P(ID(x) > 99) }; for mut x in mut m.values_mut() { x = #5 }; for (k, mut x) in mut m.iter_mut() { if k == 2 { x = #6 } }; if m.get(1) is Some(x) && m.get(2) is Some(y) { P(ID(x), ID(y)) }", ["0", "0", "5 6"], {"slices": "E0507"}),
    ("", "var m: Map<usize, TT> = Map.new(); m.insert(1, #1); m.update(1, #2, |mut x| x = #3); m.change(1, |mut x| x = #4); m.get_or_insert(2, #5) = #6; if m.remove(1) is Some(x) && m.get(2) is Some(y) { P(ID(x), ID(y)) }", ["4 6"], {"slices": "E0208", "(any Area)": "E0208"}),
    ("", "var m: BTree<usize, TT> = BTree.new(); m.insert(1, #1); m.insert(2, #2); let o = m.insert(1, #3); m.each_mut(|k, mut x| if k == 2 { x = #4 }); if m.get(1) is Some(x) && m.get(2) is Some(y) { P(ID(x), ID(y)) }", ["3 4"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("", "var m: Map<usize, TT> = Map.new(); m.insert(1, #1); let c: Vec<view TT> = m.values().collect(); P(c.len, ID(c[0]));", ["1 1"], {}),
    ("", "var d: Deque<TT> = Deque.new(); d.push_back(#1); d.push_front(#2); d.change(0, |mut x| x = #3); for x in d.iter() { P(ID(x)) }", ["3", "1"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("", "var h = Both { v: #1, w: #2, k: 3 }; h.v = #4; swap(mut h.v, mut h.w); let o = replace(mut h.w, #5); P(ID(h.v), ID(h.w), ID(o), h.k);", ["2 5 4 3"], {"slices": "E0507"}),
    ("", "var h = Both { v: #1, w: #2, k: 3 }; let g = Both { v: #3, ..move h }; P(ID(g.v), ID(g.w), g.k);", ["3 2 3"], {}),
    ("", "var h = Both { v: #1, w: #2, k: 3 }; let f = |first: bool| { if first { h.v = #4 } else { h.w = #5 } }; f(true); f(false); P(ID(h.v), ID(h.w));", ["4 5"], {}),
    ("", "var h = Both { v: #1, w: #2, k: 3 }; let Both { v, w, .. } = move h; P(ID(v), ID(w));", ["1 2"], {}),
    ("", "var h = Both { v: #1, w: #2, k: 3 }; if true { let Both { mut v, w, .. } = mut h; v = #7; P(ID(w)) }; P(ID(h.v));", ["2", "7"], {}),
    ("", "var hs: Vec<Both> = [Both { v: #1, w: #2, k: 3 }, Both { v: #3, w: #4, k: 5 }]; for mut h in mut hs { h.v = #6 }; for mut h in mut hs.iter_mut() { swap(mut h.v, mut h.w) }; P(ID(hs[0].v), ID(hs[0].w), ID(hs[1].v), hs[1].k);", ["2 6 4 5"], {"slices": "E0507", "strict": "E0502"}),
    ("", "var o: Option<TT> = Some(#1); if o is Some(mut x) { x = #2 }; if o is Some(x) { P(ID(x)) }; let t = o.take(); if t is Some(x) { P(ID(x), o.is_none()) }", ["2", "2 1"], {}),
    ("", "var o: Option<TT> = Some(#1); let n = o.insert(#2); let a = o.take(); P(if a is Some(x) { ID(x) } else { 99 }, if n is Some(x) { ID(x) } else { 99 });", ["2 1"], {}),
    ("", "let o: Option<TT> = Some(#1); let n = o.map(|x| ID(x)); let z = Some(#2).zip(Some(5u8)); if z is Some((x, y)) { P(if n is Some(q) { q } else { 99 }, ID(x), y) }", ["1 2 5"], {}),
    ("", "var t = (#1, 7u8, #2); t.0 = #3; swap(mut t.0, mut t.2); let (a, b, c) = move t; P(ID(a), b, ID(c));", ["2 7 3"], {"slices": "E0507"}),
    ("", "var a: [TT; 3] = [#1, #2, #3]; a[1] = #4; for mut x in mut a { if ID(x) == ID(#1) { x = #5 } }; P(ID(a[1]), a.len);", ["4 3"], {}),
    ("", "var a: [TT; 3] = [#1, #2, #3]; let i = far(2); a[i] = #4; let o = replace(mut a[i], #5); a.swap(0, i); P(ID(a[0]), ID(a[1]), ID(a[2]), ID(o));", ["5 2 1 4"], {"slices": "E0507"}),
    ("", "var x = Box.new(#1); let o = replace(mut x.contents_mut(), #2); x.contents_mut() = #3; P(ID(o), ID(x.contents())); P(ID(x.unbox()));", ["1 3", "3"], {"slices": "E0208"}),
    ("", "var x: TT = #1; let f = |n: usize| { if n > 0 { x = #2 } }; f(1); P(ID(x));", ["2"], {}),
    ("", "var x: TT = #1; if true { defer x = #3; P(ID(x)) }; P(ID(x));", ["1", "3"], {}),
    ("", "let x: TT = #1; let f = || ID(x); let g = move || f(); P(g());", ["1"], {}),
    ("", "var x: TT = #1; var y: TT = #2; for i in 0..3 { swap(mut x, mut y) }; P(ID(x), ID(y));", ["2 1"], {"slices": "E0507"}),
    ("", "let r = failing(#1, false) else { return }; P(ID(r)); let q = failing(#2, true) catch { Broken { v, .. } => move v }; P(ID(q));", ["1", "2"], {}),
    ("", "let q = if far(1) == 1 { #1 } else { #2 }; let w = match far(3) { 3 => #3, _ => #4 }; P(ID(q), ID(w));", ["1 3"], {}),
    ("", "var l: Vec<TT> = []; for x in two_of(#1, #2) { l.push(move x) }; P(l.len, ID(l[0]), ID(l[1]));", ["2 1 2"], {}),
    ("L", "for mut x in mut places(mut l) { x = #6 }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["6 6 6 3"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("L", "for mut p in mut pieces(mut l) { p[0] = #6; P(p.len) }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["1", "1", "1", "6 6 6 3"], {}),
    ("L", "let ps: Vec<mut [TT]> = pieces(mut l).collect(); P(ps.len, ps[0].len, ps[2].len, ID(ps[1][0]));", ["3 1 1 2"], {}),
    ("L", "for (mut p, i) in mut pieces(mut l).zip(0..3usize) { if i == 1 { p[0] = #6 } }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["1 6 3 3"], {}),
    ("L", "for (a, b) in pieces(mut l).zip([#4, #5].into_iter()) { P(a.len, ID(a[0]), ID(b)) }", ["1 1 4", "1 2 5"], {}),
    ("", "var a: [usize; 6] = [1, 2, 3, 4, 5, 6]; for mut p in mut pairs_in(mut a) { p[0] = 9; p[1] += 1 }; let ps: Vec<mut [usize]> = pairs_in(mut a).collect(); P(ps.len, ps[2].len, ps[2][1], ps[0][0], ps[1][1], ID(#1));", ["3 2 7 9 5 1"], {}),
    ("", "var o: Option<mut [usize]> = None; var a = [1usize, 2, 3]; o = Some(mut a[1..]); if o is Some(mut s) { s[0] = 8 }; P(a[1], ID(#1));", ["8 1"], {}),
    ("L", "let v = view_of(l, 1); let s = part_of(l, 1); P(ID(v), ID(s[1]), s.len);", ["2 3 2"], {}),
    ("L", "slot_of(mut l, 1) = #6; slot_of(mut l, 2) = #7; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["1 6 7 3"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("L", "part_of_mut(mut l, 1)[0] = #6; if true { let p = part_of_mut(mut l, 1); p[1] = #7; P(p.len) }; P(ID(l[0]), ID(l[1]), ID(l[2]), l.len);", ["2", "1 6 7 3"], {}),
    ("L", "let h = Stack { l: move l }; for x in h { P(ID(x)) }", ["1", "2", "3"], {}),
    ("", "let g: any Lends = Both { v: #1, w: #2, k: 0 }; P(ID(g.lend()));", ["1"], {}),
    ("", "var g: any Places = Both { v: #1, w: #2, k: 0 }; g.slot() = #3; g.part()[0] = 5; P(g.part().len, g.part()[0]);", ["2 5"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("", "P(ID(#1)); P(Tell.tell(#1) > 99); P(ID(Tell.given(#2, #3)));", ["1", "0", "3"], {}),
    ("", "let c = comptime 3usize; let a: [TT; 2] = [#1, #2]; let b = a; P(ID(b[c - 2]));", ["2"], {}),
    ("B", "for x in l { P(ID(x)) }", ["1", "2", "3"], {"slices": "E0507"}),
    ("B", "for x in l.iter() { P(ID(x)) }", ["1", "2", "3"], {"slices": "E0507"}),
    ("B", "for x in mut l.iter_mut() { P(ID(x)) }", ["1", "2", "3"], {"slices": "E0507"}),
    ("B", "for mut x in mut l { x = #4 }; P(ID(l[0]), ID(l[2])); P(ID(p1), ID(p2), ID(p3));", ["4 4", "4 4 4"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("B", "for mut x in mut l.iter_mut() { x = #4 }; P(ID(l[0]), ID(l[2])); P(ID(p1), ID(p2), ID(p3));", ["4 4", "4 4 4"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("B", "for (i, mut x) in mut l.iter_mut().enumerate() { if i == 1 { x = #5 } }; P(ID(p1), ID(p2), ID(p3));", ["1 5 3"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("B", "let c: Vec<usize> = l.iter().map(|x| ID(x)).collect(); P(c[0], c[1], c[2], c.len);", ["1 2 3 3"], {"slices": "E0507"}),
    ("B", "for (a, b) in l.iter().zip(l[1..].iter()) { P(ID(a), ID(b)) }", ["1 2", "2 3"], {"slices": "E0507"}),
    ("B", "l.swap(0, 2); l[1] = #6; P(ID(l[0]), ID(l[1]), ID(l[2])); P(ID(p1), ID(p2), ID(p3));", ["3 6 1", "1 6 3"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("B", "l.reverse(); if l.first() is Some(x) { P(ID(x)) }; if l.last() is Some(x) { P(ID(x)) }; if l.first_mut() is Some(mut x) { x = #7 }; P(ID(p1), ID(p2), ID(p3));", ["3", "1", "1 2 7"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("B", "if l.pop() is Some(x) { P(ID(x)) }; P(l.len); let y = mut l.remove(0); y = #8; P(ID(l[0])); P(ID(p1));", ["3", "2", "2", "8"], {"slices": "E0507", "(any Area)": "E0208", "strict": "E0507"}),
    ("B", "let s = l.iter().fold(0usize, |a, x| a * 10 + ID(x)); P(s);", ["123"], {"slices": "E0507"}),
    ("B", "l.retain(|x| ID(x) != ID(#2)); P(l.len, ID(l[0]), ID(l[l.len - 1]));", ["2 1 3"], {"slices": "E0507"}),
    ("B", "for w in l.chunks(2) { P(w.len, ID(w[0])) }; if l.split_first() is Some((a, rest)) { P(ID(a), ID(rest[0])) }", ["2 1", "1 3", "1 2"], {"slices": "E0507"}),
    ("B", "var v: Vec<usize> = []; for x in l.into_iter() { v.push(ID(x)) }; P(v[0], v[1], v[2]);", ["1 2 3"], {"slices": "E0507"}),
    ("B", "swap(mut l[0], mut l[1]); P(ID(l[0]), ID(l[1])); let o = replace(mut l[2], #9); P(ID(o)); P(ID(p1), ID(p2), ID(p3));", ["2 1", "3", "2 1 9"], {"slices": "E0507", "(any Area)": "E0208", "strict": "E0502"}),
    ("B", "put(mut l[0], #5); with(mut l[1], |mut x| x = #6); P(ID(p1), ID(p2), ID(p3));", ["5 6 3"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("", "var p1 = #1; var p2 = #2; if true { var o: Option<mut TT> = Some(mut p1); if o is Some(x) { P(ID(x)) }; if o is Some(mut x) { x = #3 } }; P(ID(p1), ID(p2));", ["1", "3 2"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("", "var p1 = #1; var p2 = #2; if true { var m: Map<usize, mut TT> = Map.new(); m.insert(1, mut p1); m.insert(2, mut p2); if m.get(1) is Some(x) { P(ID(x)) }; for x in m.values() { P(ID(x) > 999) }; if m.get_mut(2) is Some(mut x) { x = #4 }; for (k, mut x) in mut m.iter_mut() { if k == 1 { x = #5 } }; if m.get(2) is Some(x) { P(ID(x)) } }; P(ID(p1), ID(p2));", ["1", "0", "0", "4", "5 4"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("", "var p1 = #1; var p2 = #2; if true { let t: (mut TT, u8) = (mut p1, 3u8); P(ID(t.0), t.1); t.0 = #6; let (a, b) = t; P(ID(a), b) }; P(ID(p1));", ["1 3", "6 3", "6"], {"slices": "E0507", "(any Area)": "E0208"}),
    ("", "var p1 = #1; var p2 = #2; if true { let b: Box<mut TT> = Box.new(mut p1); P(ID(b.contents())) }; P(ID(p1), ID(p2));", ["1", "1 2"], {"slices": "E0507"}),
    ("", "var p1 = #1; var p2 = #2; if true { var d: Deque<mut TT> = Deque.new(); d.push_back(mut p1); d.push_front(mut p2); for x in d.iter() { P(ID(x)) }; d.change(0, |mut x| x = #7); if d.pop_back() is Some(mut x) { x = #8 } }; P(ID(p1), ID(p2));", ["2", "1", "8 7"], {"slices": "E0507", "(any Area)": "E0208", "strict": "E0502"}),
]
HELPERS = {
    "Both": "struct Both { v: TT, w: TT, k: u8, b: [u8; 2] = [1, 2], e: Vec<u8> = [] }",
    "Broken": "struct Broken { v: TT, k: u8 }",
    "failing": "@noinline\nfn failing(move v: TT, there: bool) -> TT fails Broken { if there { fail Broken { v: move v, k: 1 } }; move v }",
    "two_of": "fn two_of(move a: TT, move b: TT) -> Iter<TT> { yield move a; yield move b }",
    "places": "fn places(mut l: [TT]) -> Iter<mut TT> { for mut x in mut l { yield x } }",
    "pieces": "fn pieces(mut l: [TT]) -> Iter<mut [TT]> { if l.len < 3 { return }; let (a, mut rest) = l.split_at_mut(1); yield a; if rest.len < 1 { return }; let (b, c) = rest.split_at_mut(1); yield b; yield c }",
    "pairs_in": "fn pairs_in(mut l: [usize]) -> Iter<mut [usize]> { if l.len < 6 { return }; let (a, mut rest) = l.split_at_mut(2); yield a; if rest.len < 2 { return }; let (b, c) = rest.split_at_mut(2); yield b; yield c }",
    "view_of": "@noinline\nfn view_of(l: [TT], i: usize) -> view TT { l[i] }",
    "part_of": "@noinline\nfn part_of(l: [TT], i: usize) -> [TT] { l[i..] }",
    "slot_of": "@noinline\nfn slot_of(mut l: [TT], i: usize) -> mut TT { l[i] }",
    "part_of_mut": "@noinline\nfn part_of_mut(mut l: [TT], i: usize) -> mut [TT] { l[i..] }",
    "Stack": "struct Stack { l: Vec<TT> }\nimpl Stack { fn iter(self) -> Iter<view TT> { for x in self.l { yield x } } }",
    "Lends": "trait Lends { fn lend(self) -> view TT }\nimpl Lends for Both { fn lend(self) -> view TT { self.v } }",
    "Places": "trait Places {\n    fn slot(mut self) -> mut TT\n    fn part(mut self) -> mut [u8] from self\n}\nimpl Places for Both {\n    fn slot(mut self) -> mut TT { self.v }\n    fn part(mut self) -> mut [u8] from self { self.b[..] }\n}",
    "Tell": "service Tell {\n    fn tell(v: TT) -> usize\n    fn given(move a: TT, move b: TT) -> TT\n}\nstruct Teller {}\nimpl Tell for Teller {\n    fn tell(self, v: TT) -> usize { id_in(v) }\n    fn given(self, move a: TT, move b: TT) -> TT { move b }\n}",
}
SLICES = {t for t in TYPES if t.startswith("[") and "; " not in t}
VIEWS = {t for t in TYPES if re.search(r"\bview\b|\bstr\b|^Slice$|\[\w+\]", t)} - SLICES


def code(numbers, t):
    make, look = TYPES[t]
    texts, used = [], []
    for i in numbers:
        base, text, _, _ = FORMS[i]
        text = re.sub(r"#(\d)", r"make(\1)", LISTS[base] + text)
        text = inner(inner(text, "P", lambda a: f"row({i}, [" + ", ".join(f"({x.strip()}) as usize" for x in parts(a)) + "])"), "ID", lambda a: f"id_in({a})")
        if "Tell." in text:
            text = "provide Tell = Teller {}; " + text
        texts.append(f"@noinline\nfn form_{i}() needs Alloc, Out {{\n    {text}\n}}")
        used.append(text)
    found, todo = [], "\n".join(used)
    while more := [h for h in HELPERS if h not in found and re.search(rf"\b{h}\b", todo)]:
        found += more
        todo = "\n".join(HELPERS[h] for h in more)
    own = [f"fn make(n: usize) -> TT needs Alloc {{ {make} }}", f"fn id_in(x: TT) -> usize {{ {look} }}"]
    shown = [re.sub(r"\bTT\b", lambda m: f"({t})" if " fn" in t else t, x) for x in own + [HELPERS[h] for h in found] + texts]
    want = [f"{i} {line}" for i in numbers for line in FORMS[i][2]]
    return whole(shown, [f"    form_{i}()" for i in numbers], want)


def refusal(i, t):
    refused = FORMS[i][3]
    return refused.get("slices" if t in SLICES else t)


def may_be_refused(i, t):
    return refusal(i, t) is None and "strict" in FORMS[i][3] and (t in VIEWS or t == "(any Area)")
