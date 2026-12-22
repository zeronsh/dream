pub struct Comment<'a> {
    pub at: usize,
    pub text: &'a str,
    pub own_line: bool,
    pub blank_before: bool,
}

impl Comment<'_> {
    pub fn is_line(&self) -> bool {
        self.text.starts_with("//")
    }
    pub fn ends_line(&self) -> bool {
        self.own_line || self.is_line() || self.text.contains('\n')
    }
}

fn block_comment_end(b: &[u8], from: usize) -> usize {
    let (mut i, mut depth) = (from, 0);
    while i + 1 < b.len() {
        match (b[i], b[i + 1]) {
            (b'/', b'*') => depth += 1,
            (b'*', b'/') if depth == 1 => return i + 2,
            (b'*', b'/') => depth -= 1,
            _ => {
                i += 1;
                continue;
            }
        }
        i += 2;
    }
    b.len()
}

pub fn comments<'a>(gap: &'a str, out: &mut Vec<Comment<'a>>) -> usize {
    out.clear();
    let b = gap.as_bytes();
    let (mut i, mut newlines) = (0, 0);
    while i < b.len() {
        if b[i] != b'/' {
            newlines += (b[i] == b'\n') as usize;
            i += 1;
            continue;
        }
        let start = i;
        i = if b.get(i + 1) == Some(&b'/') { b[i..].iter().position(|c| *c == b'\n').map_or(b.len(), |n| i + n) } else { block_comment_end(b, i) };
        out.push(Comment { at: start, text: gap[start..i].trim_end(), own_line: newlines > 0, blank_before: newlines > 1 });
        newlines = 0;
    }
    newlines
}
