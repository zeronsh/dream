use super::glue::Glue;
use std::collections::BTreeSet;

const CORE: &str = include_str!("loader/core.js");
const END: &str = include_str!("loader/end.js");
const PIECES: [(&str, &str); 7] = [("screen", include_str!("loader/screen.js")), ("canvas", include_str!("loader/canvas.js")), ("gpu", include_str!("loader/gpu.js")), ("sound", include_str!("loader/sound.js")), ("store", include_str!("loader/store.js")), ("net", include_str!("loader/net.js")), ("peer", include_str!("loader/peer.js"))];

pub fn write(name: &str, asked: &BTreeSet<&str>, glue: &Glue) -> String {
    let used = PIECES.iter().filter(|(piece, _)| asked.iter().any(|import| import.strip_prefix(piece).is_some_and(|rest| rest.starts_with('_'))));
    let (mut names, mut out) = (vec!["core(d)".to_owned()], glue.import_lines() + CORE);
    for (piece, text) in used {
        names.push(format!("{piece}(d)"));
        out.push('\n');
        out.push_str(text);
    }
    out.push('\n');
    out.push_str(&glue.functions());
    out.push('\n');
    out.push_str(&END.replace("PIECES", &names.join(", ")).replace("./NAME.wasm", &format!("./{name}.wasm")));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_loader_holds_only_the_pieces_the_module_asks_for() {
        let of = |asked: &[&str]| write("shapes", &asked.iter().copied().collect(), &Glue::default());
        let small = of(&["write", "screens"]);
        assert!(small.contains("./shapes.wasm") && small.contains("{}, core(d))"), "{small}");
        assert!(!small.contains("addEventListener") && !small.contains("NAME"));
        let drawn = of(&["canvas_rect", "screen_open"]);
        assert!(drawn.contains("core(d), screen(d), canvas(d)") && !drawn.contains("requestAdapter"));
    }
}
