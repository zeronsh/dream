use std::ops::Range;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Edit {
    pub range: Range<usize>,
    pub text: String,
}

fn blank_run(b: &[u8], from: usize) -> usize {
    from + b[from..].iter().take_while(|c| c.is_ascii_whitespace()).count()
}

pub fn edits(old: &str, new: &str) -> Vec<Edit> {
    let (a, b) = (old.as_bytes(), new.as_bytes());
    let mut out: Vec<Edit> = vec![];
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        if i < a.len() && j < b.len() && a[i] == b[j] && !a[i].is_ascii_whitespace() {
            i += 1;
            j += 1;
            continue;
        }
        let (to, till) = (blank_run(a, i), blank_run(b, j));
        if to == i && till == j {
            return vec![Edit { range: 0..old.len(), text: new.to_owned() }];
        }
        if a[i..to] != b[j..till] {
            out.push(Edit { range: i..to, text: new[j..till].to_owned() });
        }
        (i, j) = (to, till);
    }
    out
}

pub fn apply(old: &str, edits: &[Edit]) -> String {
    let mut out = String::with_capacity(old.len());
    let mut at = 0;
    for e in edits {
        out.push_str(&old[at..e.range.start]);
        out.push_str(&e.text);
        at = e.range.end;
    }
    out + &old[at..]
}
