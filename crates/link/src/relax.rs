use crate::image::{addresses_in_text, link_pieces};
use crate::pieces::Pieces;
use crate::{LinkError, Options, Program};
use dream_base::par::par_map;
use dream_ir::Sym;
use dream_obj::{Code, Reloc, RelocTarget};

const REACH_OF_A_CALL: u32 = 1 << 20;
const MARGIN: u32 = 16 << 10;
const AT_ONCE: usize = 16;

pub(crate) fn link(p: &Program<'_>, pieces: &Pieces, options: Options) -> Result<Vec<u8>, LinkError> {
    let options = Options { relax: false, ..options };
    let live = pieces.live.as_ref().map_err(LinkError::clone)?;
    let places = addresses_in_text(p, pieces, &options)?;
    let relaxed = par_map(live.functions.len(), AT_ONCE, |i| {
        let f = live.functions[i].0 as usize;
        let at = places[f]?;
        let is_near = |r: &Reloc| match r.target {
            RelocTarget::Sym(Sym::Func(g)) => places[g.0 as usize].is_some_and(|to| to.abs_diff(at + r.offset) < REACH_OF_A_CALL - MARGIN),
            _ => false,
        };
        dream_rv64::relax(p.code[f].as_ref()?, is_near)
    });
    let mut code: Vec<Option<Code>> = vec![None; p.code.len()];
    let mut relaxed = relaxed.into_iter();
    for (f, short) in live.functions.iter().zip(&mut relaxed) {
        code[f.0 as usize] = short.or_else(|| p.code[f.0 as usize].clone());
    }
    let program = Program { code: &code, ..*p };
    match link_pieces(&program, &Pieces::new(&program, options.debug_info), options) {
        Err(LinkError::RelocationOutOfRange { .. }) => link_pieces(p, pieces, options),
        image => image,
    }
}
