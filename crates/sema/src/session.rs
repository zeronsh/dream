use crate::body::{Checked, check_body};
use crate::cx::Cx;
use crate::{headers, once_per_file};
use dream_ast::Sheet;
use dream_base::par::par_map;
use dream_base::{Diag, SourceMap};
use dream_thir::*;
use std::sync::OnceLock;

pub struct Session<'a> {
    cx: Cx<'a>,
    checked: Vec<OnceLock<Late>>,
}

struct Late {
    body: Option<Box<Body>>,
    hidden: Option<Ty>,
    diags: Vec<Diag>,
}

impl<'a> Session<'a> {
    pub fn new(asts: &'a [Sheet], sm: &'a SourceMap) -> (Session<'a>, Vec<Diag>) {
        let (cx, diags) = headers(asts, sm, None, Default::default());
        let checked = (0..cx.p.defs.len()).map(|_| OnceLock::new()).collect();
        let diags = once_per_file(diags.into_iter().map(|d| d.1).collect(), sm);
        (Session { cx, checked }, diags)
    }
    pub fn program(&self) -> &Program {
        &self.cx.p
    }
    pub fn source_of(&self, d: DefId) -> (usize, dream_ast::ItemId) {
        let src = &self.cx.src[d];
        (src.ast as usize, src.item)
    }
    fn late(&self, d: DefId) -> &Late {
        self.checked[d.0 as usize].get_or_init(|| {
            let has_code = matches!(self.cx.p.defs[d].kind, DefKind::Fn | DefKind::Const | DefKind::Law | DefKind::Test);
            if !has_code {
                return Late { body: None, hidden: None, diags: vec![] };
            }
            let Checked { body, hidden, diags, .. } = check_body(&self.cx, d, &mut Default::default());
            Late { body, hidden, diags }
        })
    }
    pub fn check(&self, defs: &[DefId]) -> Vec<Diag> {
        let mut diags: Vec<Diag> = par_map(defs.len(), 8, |i| self.late(defs[i]).diags.clone()).into_iter().flatten().collect();
        diags.sort_by_key(|d| (d.span, d.code));
        once_per_file(diags, self.cx.sm)
    }
}

impl Bodies for Session<'_> {
    fn body(&self, d: DefId) -> Option<&Body> {
        self.checked.get(d.0 as usize)?;
        self.late(d).body.as_deref()
    }
    fn hidden(&self, d: DefId) -> Option<Ty> {
        self.cx.p.opaque.get(&d)?;
        self.late(d).hidden
    }
}
