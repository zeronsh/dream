enum Node {
    One(Vec<(char, char)>, bool),
    Any,
    LineEnd,
    Boundary,
    Group(Vec<Vec<Node>>, Option<usize>),
    Look { ahead: bool, wanted: bool, inside: Vec<Vec<Node>> },
    Repeat(Box<Node>, usize, usize),
}

pub struct Regex {
    choices: Vec<Vec<Node>>,
    groups: usize,
}
pub type Groups = Vec<Option<(usize, usize)>>;

struct Reader {
    text: Vec<char>,
    at: usize,
    groups: usize,
}
impl Reader {
    fn next(&mut self) -> char {
        self.at += 1;
        self.text[self.at - 1]
    }
    fn eat(&mut self, wanted: &str) -> bool {
        let found = wanted.chars().enumerate().all(|(i, c)| self.text.get(self.at + i) == Some(&c));
        self.at += if found { wanted.chars().count() } else { 0 };
        found
    }
    fn choices(&mut self) -> Vec<Vec<Node>> {
        let mut out = vec![vec![]];
        while self.at < self.text.len() && self.text[self.at] != ')' {
            if self.eat("|") {
                out.push(vec![]);
                continue;
            }
            let node = self.node();
            let node = match self.text.get(self.at) {
                Some('*') => Node::Repeat(Box::new(node), 0, usize::MAX),
                Some('+') => Node::Repeat(Box::new(node), 1, usize::MAX),
                Some('?') => Node::Repeat(Box::new(node), 0, 1),
                Some(c) => {
                    assert!(*c != '{', "counted repetition is not supported");
                    out.last_mut().unwrap().push(node);
                    continue;
                }
                None => {
                    out.last_mut().unwrap().push(node);
                    continue;
                }
            };
            self.at += 1;
            assert!(!matches!(self.text.get(self.at), Some('?' | '+')), "only greedy repetition is supported");
            out.last_mut().unwrap().push(node);
        }
        out
    }
    fn node(&mut self) -> Node {
        match self.next() {
            '(' => {
                let look = |ahead, wanted| Some((ahead, wanted));
                let kind = if self.eat("?=") {
                    look(true, true)
                } else if self.eat("?!") {
                    look(true, false)
                } else if self.eat("?<=") {
                    look(false, true)
                } else if self.eat("?<!") {
                    look(false, false)
                } else {
                    None
                };
                let number = (kind.is_none() && !self.eat("?:")).then(|| {
                    self.groups += 1;
                    self.groups
                });
                let inside = self.choices();
                assert!(self.eat(")"), "a group is not closed");
                assert!(!matches!(kind, Some((false, _))) || inside.iter().flatten().all(|n| matches!(n, Node::One(..) | Node::Any)), "what stands before has one character for each part");
                match kind {
                    Some((ahead, wanted)) => Node::Look { ahead, wanted, inside },
                    None => Node::Group(inside, number),
                }
            }
            '.' => Node::Any,
            '$' => Node::LineEnd,
            '[' => {
                let not = self.eat("^");
                let mut set = vec![];
                while !self.eat("]") {
                    let c = self.next();
                    if c == '\\' {
                        let c = self.next();
                        set.extend(class(c));
                    } else if self.text[self.at] == '-' && self.text[self.at + 1] != ']' {
                        self.at += 1;
                        set.push((c, self.next()));
                    } else {
                        set.push((c, c));
                    }
                }
                Node::One(set, !not)
            }
            '\\' => match self.next() {
                'b' => Node::Boundary,
                c => Node::One(class(c), true),
            },
            c => Node::One(vec![(c, c)], true),
        }
    }
}
fn class(c: char) -> Vec<(char, char)> {
    match c {
        'w' => vec![('a', 'z'), ('A', 'Z'), ('0', '9'), ('_', '_')],
        'd' => vec![('0', '9')],
        's' => vec![(' ', ' '), ('\t', '\r')],
        'n' => vec![('\n', '\n')],
        c => {
            assert!(!c.is_ascii_alphanumeric(), "`\\{c}` is not supported");
            vec![(c, c)]
        }
    }
}
fn is_word(c: Option<&char>) -> bool {
    c.is_some_and(|c| c.is_alphanumeric() || *c == '_')
}

struct Matcher<'a> {
    text: &'a [char],
    groups: Groups,
}
type Then<'k> = &'k mut dyn FnMut(&mut Matcher, usize) -> bool;

impl Matcher<'_> {
    fn choice(&mut self, choices: &[Vec<Node>], at: usize, then: Then) -> bool {
        choices.iter().any(|c| self.all(c, at, then))
    }
    fn all(&mut self, nodes: &[Node], at: usize, then: Then) -> bool {
        match nodes.split_first() {
            None => then(self, at),
            Some((first, rest)) => self.node(first, at, &mut |m, at| m.all(rest, at, then)),
        }
    }
    fn single(&self, node: &Node, at: usize) -> Option<bool> {
        let c = self.text.get(at);
        Some(match node {
            Node::One(set, wanted) => c.is_some_and(|c| set.iter().any(|(a, b)| a <= c && c <= b) == *wanted),
            Node::Any => c.is_some_and(|c| *c != '\n'),
            _ => return None,
        })
    }
    fn node(&mut self, node: &Node, at: usize, then: Then) -> bool {
        match node {
            Node::One(..) | Node::Any => self.single(node, at) == Some(true) && then(self, at + 1),
            Node::LineEnd => matches!(self.text.get(at), None | Some('\n')) && then(self, at),
            Node::Boundary => is_word(at.checked_sub(1).and_then(|i| self.text.get(i))) != is_word(self.text.get(at)) && then(self, at),
            Node::Group(inside, number) => self.choice(inside, at, &mut |m, end| {
                let Some(n) = number else { return then(m, end) };
                let before = m.groups[*n].replace((at, end));
                then(m, end) || {
                    m.groups[*n] = before;
                    false
                }
            }),
            Node::Look { ahead, wanted, inside } => {
                let found = if *ahead { self.choice(inside, at, &mut |_, _| true) } else { inside.iter().any(|c| c.len() <= at && self.all(c, at - c.len(), &mut |_, end| end == at)) };
                found == *wanted && then(self, at)
            }
            Node::Repeat(inside, least, most) => {
                if self.single(inside, at).is_some() {
                    let mut n = 0;
                    while n < *most && self.single(inside, at + n) == Some(true) {
                        n += 1;
                    }
                    return n >= *least && (*least..=n).rev().any(|n| then(self, at + n));
                }
                if *most > 0 && self.node(inside, at, &mut |m, end| end > at && m.repeat(inside, least.saturating_sub(1), most.saturating_sub((*most != usize::MAX) as usize), end, then)) {
                    return true;
                }
                *least == 0 && then(self, at)
            }
        }
    }
    fn repeat(&mut self, inside: &Node, least: usize, most: usize, at: usize, then: Then) -> bool {
        if most > 0 && self.node(inside, at, &mut |m, end| end > at && m.repeat(inside, least.saturating_sub(1), if most == usize::MAX { most } else { most - 1 }, end, then)) {
            return true;
        }
        least == 0 && then(self, at)
    }
}

impl Regex {
    pub fn new(pattern: &str) -> Regex {
        let mut r = Reader { text: pattern.chars().collect(), at: 0, groups: 0 };
        let choices = r.choices();
        assert!(r.at == r.text.len(), "`{pattern}` has a `)` too many");
        Regex { choices, groups: r.groups }
    }
    pub fn at(&self, text: &[char], at: usize) -> Option<Groups> {
        let mut m = Matcher { text, groups: vec![None; self.groups + 1] };
        let mut end = at;
        let found = m.choice(&self.choices, at, &mut |_, e| {
            end = e;
            true
        });
        m.groups[0] = Some((at, end));
        found.then_some(m.groups)
    }
}

#[test]
fn patterns() {
    let first = |p: &str, text: &str| {
        let text: Vec<char> = text.chars().collect();
        let r = Regex::new(p);
        (0..=text.len()).find_map(|i| r.at(&text, i)).map(|g| g.iter().map(|g| g.map_or("-".into(), |(a, b)| text[a..b].iter().collect::<String>())).collect::<Vec<_>>().join(" "))
    };
    assert_eq!(first("(a|b)+c", "xabac").as_deref(), Some("abac a"));
    assert_eq!(first("\\b\\d[\\d_]*(?:\\.\\d+)?\\b", "a1 1_0.25").as_deref(), Some("1_0.25"));
    assert_eq!(first("(?<!\\.)\\bif\\b(?!x)", "a.if gif if").as_deref(), Some("if"));
    assert_eq!(first("(?<![<=] |\\()by", "<= by (by by").as_deref(), Some("by"));
    assert_eq!(first("(?<=[<=] |\\()by.", "by <= by1").as_deref(), Some("by1"));
    assert_eq!(first("(?<![<=] |\\()by", "= by (by"), None);
    assert_eq!(first("(x)?y$", "zy\n").as_deref(), Some("y -"));
    assert_eq!(first("[^\\s\\w,]|\\b(?:fn|in)\\b", "a, in").as_deref(), Some("in"));
    assert_eq!(first("(?:a*)*b", "aaac"), None);
}
