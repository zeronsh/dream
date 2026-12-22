use crate::lexer::Lexed;
use dream_ast::Token;
use dream_ast::token::TokenKind;
use dream_base::{FxHashMap, Span, Symbol};

const TOKEN: usize = 16;

pub fn pack(lexed: &Lexed) -> Option<Vec<u8>> {
    if !lexed.diags.is_empty() {
        return None;
    }
    let mut numbers = FxHashMap::default();
    let mut symbols: Vec<Symbol> = vec![];
    let mut tokens = Vec::with_capacity(lexed.tokens.len() * TOKEN);
    for t in &lexed.tokens {
        let val = if t.kind.is_open() {
            t.val
        } else {
            *numbers.entry(t.sym()).or_insert_with(|| {
                symbols.push(t.sym());
                symbols.len() as u32 - 1
            })
        };
        for word in [t.lo, t.hi, val] {
            tokens.extend(word.to_le_bytes());
        }
        tokens.extend([t.kind as u8, t.nl as u8, t.ws as u8, 0]);
    }
    let mut out = vec![];
    for n in [symbols.len(), lexed.sites.len(), lexed.tokens.len()] {
        out.extend((n as u32).to_le_bytes());
    }
    symbols.iter().for_each(|s| out.extend((s.as_str().len() as u32).to_le_bytes()));
    lexed.sites.iter().for_each(|s| out.extend(s.to_le_bytes()));
    out.extend(tokens);
    symbols.iter().for_each(|s| out.extend(s.as_str().as_bytes()));
    Some(out)
}

fn words(bytes: &[u8]) -> impl ExactSizeIterator<Item = u32> {
    bytes.as_chunks().0.iter().map(|b| u32::from_le_bytes(*b))
}

pub fn unpack(data: &[u8], base: u32) -> Lexed {
    let (counts, rest) = data.split_at(12);
    let [symbols, sites, tokens] = words(counts).map(|n| n as usize).collect::<Vec<_>>()[..] else { unreachable!() };
    let (lengths, rest) = rest.split_at(symbols * 4);
    let (sites, rest) = rest.split_at(sites * 4);
    let (tokens, names) = rest.split_at(tokens * TOKEN);
    let names = std::str::from_utf8(names).expect("packed names are text");
    let mut at = 0;
    let symbols: Vec<Symbol> = words(lengths)
        .map(|n| {
            at += n as usize;
            Symbol::intern(&names[at - n as usize..at])
        })
        .collect();
    let token = |t: &[u8; TOKEN]| {
        let word = |i: usize| u32::from_le_bytes([t[i], t[i + 1], t[i + 2], t[i + 3]]);
        let kind = TokenKind::from_code(t[12]);
        let val = if kind.is_open() { word(8) } else { symbols[word(8) as usize].0 };
        Token { lo: word(0) + base, hi: word(4) + base, val, kind, nl: t[13] != 0, ws: t[14] != 0 }
    };
    Lexed { tokens: tokens.as_chunks().0.iter().map(token).collect(), sites: words(sites).collect(), diags: vec![], damaged: Span::NONE, strays: 0, resumes: None }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;

    #[test]
    fn unpacking_equals_lexing() {
        let text = include_str!("../testdata/design.dream");
        for base in [1, 70_000] {
            let direct = lex(text, base);
            let unpacked = unpack(&pack(&lex(text, 0)).unwrap(), base);
            assert_eq!(direct.tokens, unpacked.tokens);
            assert_eq!(direct.sites, unpacked.sites);
        }
        assert!(pack(&lex("fn f( {", 0)).is_none());
    }
}
