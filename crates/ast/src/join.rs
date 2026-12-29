use crate::*;
use dream_base::alloc::apart;
use dream_base::folding::Rows;
use dream_base::image::Zone;
use dream_base::index::Idx;
use dream_base::par::{Gather, par_map_large};

macro_rules! joined {
    ($($arena:ident: $t:ty),* $(,)?) => {
        #[derive(Clone, Copy, Default)]
        pub struct Offsets { tokens: u32, $($arena: u32),* }

        impl Offsets {
            fn after(self, a: &Ast) -> Offsets {
                Offsets { tokens: self.tokens + a.tokens.len() as u32 - 1, $($arena: self.$arena + a.$arena.raw.len() as u32),* }
            }
        }

        impl Ast {
            pub fn beside(&self) -> Ast {
                Ast { file: self.file, written: 1, tokens: self.tokens[self.tokens.len() - 1..].to_vec().into(), ..Ast::default() }
            }
            pub fn append(&mut self, made: Ast) -> Offsets {
                let by = Offsets::default().after(self);
                let tokens = &made.tokens[1..];
                make_room(&mut self.tokens, tokens.len());
                self.tokens.extend(tokens.iter().map(|t| moved_token(t, &by)));
                $(
                    make_room(&mut self.$arena.raw, made.$arena.raw.len());
                    self.$arena.raw.extend(made.$arena.raw.iter().map(|x| x.moved(&by)));
                )*
                self.speaks_c |= made.speaks_c;
                by
            }
        }

        struct Whole { tokens: Gather<Token>, $($arena: Gather<$t>),* }

        impl Whole {
            fn new(len: &Offsets) -> Whole {
                Whole { tokens: Gather::new(len.tokens as usize + 1), $($arena: Gather::new(len.$arena as usize)),* }
            }
            fn put(&self, a: &Ast, by: &Offsets, is_last: bool) {
                let tokens = &a.tokens[..a.tokens.len() - !is_last as usize];
                self.tokens.put(by.tokens as usize, tokens.iter().map(|t| moved_token(t, by)));
                $(self.$arena.put(by.$arena as usize, a.$arena.raw.iter().map(|x| x.moved(by)));)*
            }
            fn finish(self, file: FileIdOpt, trusted: Option<Span>, small: Option<Span>, speaks_c: bool, sites: Vec<u32>, root: Vec<ItemId>) -> Ast {
                let tokens = self.tokens.finish();
                Ast { damaged: Span::NONE, strays: 0, file, trusted, small, speaks_c, sites, root, written: tokens.len(), tokens: tokens.into(), $($arena: from_raw(self.$arena.finish())),* }
            }
        }
    };
}

fn moved_token(t: &Token, by: &Offsets) -> Token {
    if t.kind.is_open() { Token { val: t.val + by.tokens, ..*t } } else { *t }
}
fn make_room<T>(of: &mut Vec<T>, more: usize) {
    if of.capacity() - of.len() < more {
        of.reserve_exact(more.max(of.len() / 8));
    }
}

trait Arena<T> {
    fn of(raw: Vec<T>) -> Self;
}
impl<I: Idx, T> Arena<T> for IndexVec<I, T> {
    fn of(raw: Vec<T>) -> Self {
        IndexVec::from_raw(raw)
    }
}
impl<T> Arena<T> for Pool<T> {
    fn of(raw: Vec<T>) -> Self {
        Pool { raw }
    }
}
impl<T, A: Arena<T> + Rows> Arena<T> for Folding<A> {
    fn of(raw: Vec<T>) -> Self {
        A::of(raw).into()
    }
}
fn from_raw<T, A: Arena<T>>(raw: Vec<T>) -> A {
    A::of(raw)
}

macro_rules! emptied {
    ($($arena:ident: $t:ty),* $(,)?) => {
        impl Ast {
            pub fn take_all(&mut self) -> Ast {
                Ast {
                    tokens: exactly(&mut self.tokens).into(), sites: std::mem::take(&mut self.sites), root: std::mem::take(&mut self.root), written: self.written,
                    file: self.file, damaged: self.damaged, strays: self.strays, trusted: self.trusted.take(), small: self.small.take(), speaks_c: std::mem::take(&mut self.speaks_c),
                    $($arena: from_raw(exactly(&mut self.$arena.raw))),*
                }
            }
        }
    };
}
fn exactly<T: Copy>(all: &mut Vec<T>) -> Vec<T> {
    let bytes = size_of_val(&all[..]);
    let step = if bytes > 1 { (1 << (bytes - 1).ilog2()) / 4 } else { 1 };
    let mut to = Vec::with_capacity(bytes.next_multiple_of(step.max(16)) / size_of::<T>());
    to.extend_from_slice(all);
    all.clear();
    leave_images(all);
    to
}
pub fn leave_images<T>(used_again: &mut Vec<T>) {
    if !matches!(Zone::of(used_again.as_ptr().cast()), Zone::System | Zone::Aside) {
        let room = used_again.capacity();
        *used_again = apart(|| Vec::with_capacity(room));
    }
}

macro_rules! arenas {
    ($do:ident) => {
        $do! {
            items: Item, exprs: Expr, pats: Pat, tys: Ty, stmts: Stmt, expr_lists: ExprId, pat_lists: PatId, ty_lists: TyId, item_lists: ItemId, segs: PathSeg,
            generic_args: GenericArg, generic_params: GenericParam, args: Arg, params: Param, fn_ty_params: FnTyParam, closure_params: ClosureParam, fields: FieldDecl,
            variants: VariantDecl, field_inits: FieldInit, field_pats: FieldPat, arms: Arm, interp: InterpPart, attrs: Attr, wheres: WhereClause, loop_specs: LoopSpec,
            uses: UseTree, idents: Ident,
        }
    };
}
pub(crate) use arenas;
arenas!(joined);
arenas!(emptied);

pub trait Moved {
    fn moved(self, by: &Offsets) -> Self;
}

macro_rules! ids {
    ($($t:ident $arena:ident)*) => {$(
        impl Moved for $t {
            #[inline(always)]
            fn moved(self, by: &Offsets) -> $t { if self.is_none() { self } else { $t(self.0 + by.$arena) } }
        }
    )*};
}
macro_rules! all_ids {
    ($do:ident) => { $do! { ItemId items ExprId exprs PatId pats TyId tys } };
}
pub(crate) use all_ids;
all_ids!(ids);

macro_rules! lists {
    ($($t:ident $arena:ident)*) => {$(
        impl Moved for List<$t> {
            #[inline(always)]
            fn moved(self, by: &Offsets) -> Self { if self.is_empty() { self } else { List::new(self.start + by.$arena, self.len) } }
        }
    )*};
}
macro_rules! all_lists {
    ($do:ident) => {
        $do! {
            Stmt stmts ExprId expr_lists PatId pat_lists TyId ty_lists ItemId item_lists PathSeg segs GenericArg generic_args GenericParam generic_params Arg args
            Param params FnTyParam fn_ty_params ClosureParam closure_params FieldDecl fields VariantDecl variants FieldInit field_inits FieldPat field_pats Arm arms
            InterpPart interp Attr attrs WhereClause wheres LoopSpec loop_specs UseTree uses Ident idents
        }
    };
}
pub(crate) use all_lists;
all_lists!(lists);

macro_rules! same {
    ($($t:ty)*) => {$(
        impl Moved for $t {
            #[inline(always)]
            fn moved(self, _: &Offsets) -> $t { self }
        }
    )*};
}
macro_rules! all_leaves {
    ($do:ident) => { $do! { Ident Span Symbol Mode bool u8 u32 u64 UnOp BinOp FnTyKind FnFlavor VariantShape } };
}
pub(crate) use all_leaves;
all_leaves!(same);

impl<T: Moved> Moved for Option<T> {
    #[inline(always)]
    fn moved(self, by: &Offsets) -> Self {
        self.map(|x| x.moved(by))
    }
}
impl Moved for TokenRange {
    #[inline(always)]
    fn moved(self, by: &Offsets) -> TokenRange {
        if self.end == 0 { self } else { TokenRange { start: self.start + by.tokens, end: self.end + by.tokens } }
    }
}

macro_rules! structs {
    ($($t:ident { $($f:ident),* })*) => {$(
        impl Moved for $t {
            #[inline(always)]
            fn moved(self, by: &Offsets) -> $t {
                let $t { $($f),* } = self;
                $t { $($f: $f.moved(by)),* }
            }
        }
    )*};
}
macro_rules! all_structs {
    ($do:ident) => {
        $do! {
            Path { segs, span }
            PathSeg { name, args }
            GenericParam { name, bounds, const_ty }
            WhereClause { ty, bounds }
            Ty { kind, span }
            FnTyParam { name, mode, ty, from }
            Attr { name, args, arguments, applied, refused, span }
            Item { kind, name, span, is_pub, attrs, tokens }
            Generics { params, wheres }
            FnDecl { flavor, generics, params, ret, from, needs, fails, fails_from, requires, ensures, body, body_tokens }
            Param { name, mode, ty, from, default }
            FieldDecl { name, ty, from, default, attrs, ghost }
            VariantDecl { name, fields, shape, attrs }
            UseTree { path, alias, children, braced }
            Pat { kind, span }
            FieldPat { name, pat }
            Expr { kind, span }
            Arg { name, mode, value }
            FieldInit { name, mode, value }
            ClosureParam { pat, mode, ty, from }
            Arm { pat, guard, body }
            Stmt { kind, span }
        }
    };
}
pub(crate) use all_structs;
all_structs!(structs);

macro_rules! enums {
    ($($t:ident { $($unit:ident)* } { $($tuple:ident($($x:ident),*))* } { $($record:ident { $($f:ident),* })* })*) => {$(
        impl Moved for $t {
            #[inline(always)]
            fn moved(self, by: &Offsets) -> $t {
                match self {
                    $($t::$unit => $t::$unit,)*
                    $($t::$tuple($($x),*) => $t::$tuple($($x.moved(by)),*),)*
                    $($t::$record { $($f),* } => $t::$record { $($f: $f.moved(by)),* },)*
                }
            }
        }
    )*};
}
macro_rules! all_enums {
    ($do:ident) => {
        $do! {
            GenericArg {} { Ty(a) Const(a) Is(a, b) } {}
            LoopSpec {} { Invariant(a) Decreases(a) } {}
            InterpPart {} { Lit(a) } { Expr { value, spec } }
            TyKind { Error Infer } { Path(a) Slice(a) Array(a, b) Tuple(a) Option(a) Mut(a) View(a) Any(a) Shared(a) } { Fn { kind, params, ret, from, needs, fails, fails_from, like } MacroCall { path, tokens } }
            ItemKind { Error } { Fn(a) Use(a) } {
                Struct { generics, fields, invariants, linear, tuple } Enum { generics, variants } TypeAlias { generics, ty, bounds } Const { ty, value } Trait { generics, supers, items }
                Service { generics, items } Impl { generics, of, ty, items } Foreign { library, alone, items } Law { params, body } Test { params, requires, body } MacroCall { path, tokens }
            }
            PatKind { Error Wild } { Lit(a) Tuple(a) Path(a) Or(a) } {
                Bind { name, mode, sub } Range { lo, hi, inclusive } Seq { before, rest, after } TupleVariant { path, pats } Record { path, fields, rest } MacroCall { path, tokens }
            }
            StmtKind {} { Expr(a) Ghost(a) Defer(a) Assume(a) Expect(a) Item(a) } { Let { pat, mutable, ty, init, els, ghost, place } Provide { service, value } Assert { cond, by } Step { goal, by } }
            ExprKind { Error } {
                Bool(a) Char(a) Byte(a) Str(a) ByteStr(a) Interp(a) Path(a) Unary(a, b) Binary(a, b, c) Cast(a, b) Is(a, b) Field(a, b) Index(a, b) Tuple(a) Array(a) Repeat(a, b)
                Paren(a) Move(a) Place(a) Return(a) Become(a) Fail(a) Yield(a) Propagate(a) ToResult(a) Comptime(a) Quote(a)
            } {
                Int { value, suffix } Float { bits, single, suffix } Assign { op, place, value } Call { callee, args } Method { recv, name, targs, args } Range { lo, hi, inclusive }
                Struct { path, fields, base } Block { stmts, tail } If { cond, then, els } Match { scrut, mode, arms } Loop { label, specs, body } While { label, cond, specs, body }
                For { label, pat, iter, mode, specs, body } Break { label, value } Continue { label } Catch { value, arms } Else { value, block }
                Closure { params, ret, body, owned, trailing } MacroCall { path, tokens } Quant { forall, var, range, body }
            }
        }
    };
}
pub(crate) use all_enums;
all_enums!(enums);

impl Ast {
    pub fn join(parts: Vec<Ast>) -> Ast {
        let mut at = vec![Offsets::default()];
        for p in &parts {
            at.push(at[at.len() - 1].after(p));
        }
        let whole = Whole::new(&at[parts.len()]);
        let (mut sites, mut root) = (vec![], vec![]);
        for (p, by) in parts.iter().zip(&at) {
            sites.extend(p.sites.iter().map(|s| s + by.tokens));
            root.extend(p.root.iter().map(|i| i.moved(by)));
        }
        let (file, trusted, small, speaks_c) = (parts[0].file, parts[0].trusted, parts[0].small, parts.iter().any(|p| p.speaks_c));
        let last = parts.len() - 1;
        let parts: Vec<std::sync::Mutex<Option<Ast>>> = parts.into_iter().map(|p| std::sync::Mutex::new(Some(p))).collect();
        par_map_large(parts.len(), |i| {
            let part = parts[i].lock().unwrap().take().expect("a part is joined once");
            whole.put(&part, &at[i], i == last);
        });
        whole.finish(file, trusted, small, speaks_c, sites, root)
    }
}
