use std::collections::BTreeMap;

const LETTERS: [(&str, char); 2] = [("f32", 'f'), ("u32", 'u')];
const REAL: [&str; 5] = ["bitcast", "<", "f32", ">", "("];
const GIVENS: [&str; 6] = ["var", "<", "uniform", ">", "g", ":"];
const MOST_NAMES: usize = 500;

struct Given {
    name: String,
    is_real: bool,
}

fn is_of_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn tokens(text: &str) -> (Vec<&str>, Vec<bool>) {
    let (mut all, mut apart, mut rest) = (vec![], vec![], text);
    loop {
        let next = rest.trim_start();
        let Some(c) = next.chars().next() else { return (all, apart) };
        let goes_on = |k: char| is_of_word(k) || c.is_ascii_digit() && k == '.';
        let len = if is_of_word(c) { next.find(|k| !goes_on(k)).unwrap_or(next.len()) } else { c.len_utf8() };
        all.push(&next[..len]);
        apart.push(next.len() < rest.len());
        rest = &next[len..];
    }
}

fn place_of(all: &[&str]) -> Option<u32> {
    let ["g", "[", k, "]", ".", part, ..] = all else { return None };
    let k: u32 = k.strip_suffix('u')?.parse().ok()?;
    Some(k * 4 + ["x", "y", "z", "w"].iter().position(|p| p == part)? as u32)
}

fn name_of(at: usize) -> String {
    let letter = (b'a' + (at % 26) as u8) as char;
    if at < 26 { letter.to_string() } else { format!("{letter}{}", at / 26) }
}

fn givens(all: &[&str]) -> Option<BTreeMap<u32, Given>> {
    let mut uses: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    for i in 0..all.len() {
        if all[i] != "g" || all.get(i + 1) != Some(&"[") {
            continue;
        }
        let (whole, real) = uses.entry(place_of(&all[i..])?).or_default();
        *(if i >= 5 && all[i - 5..i] == REAL && all.get(i + 6) == Some(&")") { real } else { whole }) += 1;
    }
    if uses.len() > MOST_NAMES || uses.values().map(|u| u.1).sum::<usize>() < 3 {
        return None;
    }
    Some(uses.into_iter().enumerate().map(|(k, (place, (whole, real)))| (place, Given { name: name_of(k), is_real: real > whole })).collect())
}

fn struct_of(all: &BTreeMap<u32, Given>) -> String {
    let mut members: Vec<(u32, &str, bool)> = all.iter().map(|(place, g)| (*place, &g.name[..], g.is_real)).collect();
    if members[0].0 > 0 {
        members.insert(0, (0, "skipped", false));
    }
    let mut out = String::from("struct G{");
    for (i, (place, name, is_real)) in members.iter().enumerate() {
        let words = members.get(i + 1).map_or(1, |next| next.0 - place);
        if words > 1 {
            out += &format!("@size({})", words * 4);
        }
        out += &format!("{name}:{},", if *is_real { "f32" } else { "u32" });
    }
    out.push('}');
    out
}

pub fn wgsl(text: &str) -> String {
    let (all, apart) = tokens(text);
    let names = givens(&all);
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < all.len() {
        let rest = &all[i..];
        let given = |at: usize| names.as_ref().and_then(|n| n.get(&place_of(rest.get(at..)?)?));
        let is_number = all[i].starts_with(|c: char| c.is_ascii_digit());
        let (token, count) = if rest.starts_with(&REAL)
            && let Some(g) = given(5)
        {
            (if g.is_real { format!("g.{}", g.name) } else { format!("bitcast<f32>(g.{})", g.name) }, 12)
        } else if let Some(g) = given(0) {
            (if g.is_real { format!("bitcast<u32>(g.{})", g.name) } else { format!("g.{}", g.name) }, 6)
        } else if names.is_some() && rest.starts_with(&GIVENS) {
            ("var<uniform>g:G".to_owned(), rest.iter().position(|t| *t == ";").unwrap())
        } else if let ["vec2" | "vec3" | "vec4", "<", of, ">", ..] = rest
            && let Some((_, letter)) = LETTERS.iter().find(|(name, _)| name == of)
        {
            (format!("{}{letter}", all[i]), 4)
        } else if let Some(whole) = all[i].strip_suffix(".0f").filter(|w| is_number && w.bytes().all(|b| b.is_ascii_digit())) {
            (format!("{whole}f"), 1)
        } else if let ["[", k, "]", ..] = rest
            && let Some(k) = k.strip_suffix('u').filter(|k| k.bytes().all(|b| b.is_ascii_digit()))
        {
            (format!("[{k}]"), 3)
        } else {
            (all[i].to_owned(), 1)
        };
        if let (true, Some(a), Some(b)) = (apart[i], out.chars().last(), token.chars().next())
            && (is_of_word(a) && is_of_word(b) || a == b && !"(){}[]".contains(a) || a == '>' && b == '=')
        {
            out.push(' ');
        }
        out += &token;
        i += count;
    }
    out + &names.map_or(String::new(), |n| struct_of(&n))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shader_for_a_page_keeps_its_meaning_in_fewer_letters() {
        let is = |from: &str, to: &str| assert_eq!(wgsl(from), to);
        is("@vertex\nfn main(@builtin(vertex_index) vertex: u32) -> Out {\n  let v1 = -1.0f - -v0 & 10.50f;\n  return Out(vec4<f32>(0.0f, 1.0f), b[12u].x, c[1u + i]);\n}\n", "@vertex fn main(@builtin(vertex_index)vertex:u32)->Out{let v1=-1f- -v0&10.50f;return Out(vec4f(0f,1f),b[12].x,c[1u+i]);}");
        is("var<private> a: array<vec2<u32>, 2> = array<vec2<u32>, 2>();\nlet b = (a >> 2u) >= c && (d < e);\nloop {\n  break;\n}\n", "var<private>a:array<vec2u,2> =array<vec2u,2>();let b=(a>>2u)>=c&&(d<e);loop{break;}");
        let head = "@group(0) @binding(18) var<uniform> g: array<vec4<u32>, 3>;\n";
        is(&format!("{head}let a = g[0u].x + g[1u].x;"), "@group(0)@binding(18)var<uniform>g:array<vec4u,3>;let a=g[0].x+g[1].x;");
        let real = "bitcast<f32>(g[0u].y) + bitcast<f32>(g[2u].w) + bitcast<f32>(g[2u].w)";
        is(&format!("{head}let a = {real} + g[1u].x + bitcast<f32>(g[1u].x) + g[2u].w;"), "@group(0)@binding(18)var<uniform>g:G;let a=g.a+g.c+g.c+g.b+bitcast<f32>(g.b)+bitcast<u32>(g.c);struct G{skipped:u32,@size(12)a:f32,@size(28)b:u32,c:f32,}");
        is(&format!("{head}let a = {real} + g[k >> 2u][k & 3u];"), "@group(0)@binding(18)var<uniform>g:array<vec4u,3>;let a=bitcast<f32>(g[0].y)+bitcast<f32>(g[2].w)+bitcast<f32>(g[2].w)+g[k>>2u][k&3u];");
    }
}
