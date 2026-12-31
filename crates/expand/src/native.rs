use crate::compile::TyLite;
use crate::eval::{Ctl, Evaluator, R};
use crate::iter::{IterState, shared};
use crate::value::*;
use crate::world::{Head, ItemRef, ModId, World};
use dream_ast::BinOp;
use dream_ast::Token;
use dream_ast::token::link_brackets;
use dream_base::generated::QUOTED;
use dream_base::source::{MADE, TEXTS};
use dream_base::{Diag, FileId, FxHashMap, Span, Symbol, sym};
use std::cmp::Ordering;
use std::rc::Rc;
use std::sync::LazyLock;

macro_rules! natives {
    ($($v:ident $name:literal)*; $($m:ident $mname:literal)*) => {
        #[allow(non_camel_case_types)]
        #[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord)]
        pub enum Nat { Unknown, $($v,)* FIRST_MUTATOR, $($m,)* }
        static NAMES: &[(Nat, &str)] = &[$((Nat::$v, $name),)* $((Nat::$m, $mname),)*];
    };
}
natives! {
    len "len" is_empty "is_empty" clone "clone" eq "eq" ne "ne" cmp "cmp" lt "lt" le "le" gt "gt" ge "ge" max "max" min "min" clamp "clamp" to_string "to_string"
    bytes "bytes" at "at" get "get" chars "chars" char_indices "char_indices" chars_rev "chars_rev" char_count "char_count" first_char "first_char" last_char "last_char" first_chars "first_chars"
    split "split" split_once "split_once" rsplit_once "rsplit_once" lines "lines" words "words" find "find" rfind "rfind" contains "contains" count "count"
    starts_with "starts_with" ends_with "ends_with" strip_prefix "strip_prefix" strip_suffix "strip_suffix" trim "trim" trim_start "trim_start" trim_end "trim_end"
    to_upper "to_upper" to_lower "to_lower" eq_ignore_case "eq_ignore_case" repeat "repeat" join "join" as_str "as_str" to_int "to_int" to_bool "to_bool"
    to_i8 "to_i8" to_i16 "to_i16" to_i32 "to_i32" to_i64 "to_i64" to_isize "to_isize" to_u8 "to_u8" to_u16 "to_u16" to_u32 "to_u32" to_u64 "to_u64" to_usize "to_usize" to_f64 "to_f64"
    is_digit "is_digit" is_ascii "is_ascii" is_ascii_alpha "is_ascii_alpha" is_ascii_alnum "is_ascii_alnum" is_ascii_upper "is_ascii_upper" is_ascii_lower "is_ascii_lower" is_space "is_space"
    to_ascii_upper "to_ascii_upper" to_ascii_lower "to_ascii_lower" digit "digit" utf8_len "utf8_len" from_u32 "from_u32"
    first "first" last "last" iter "iter" into_iter "into_iter" rev "rev" windows "windows" chunks "chunks" split_at "split_at" split_by "split_by" to_vec "to_vec" as_slice "as_slice" capacity "capacity"
    map "map" filter "filter" filter_map "filter_map" flat_map "flat_map" skip "skip" take_while "take_while" skip_while "skip_while" step_by "step_by" enumerate "enumerate" chain "chain" zip "zip" inspect "inspect"
    peekable "peekable" each "each" fold "fold" reduce "reduce" sum "sum" product "product" min_by_key "min_by_key" max_by_key "max_by_key" any "any" all "all" position "position" nth "nth" collect "collect" partition "partition"
    is_some "is_some" is_none "is_none" unwrap "unwrap" or "or" or_else "or_else" or_default "or_default" or_try "or_try" and_then "and_then" ok_or "ok_or" as_view "as_view"
    is_ok "is_ok" is_err "is_err" ok "ok" err "err" map_err "map_err" reverse_order "reverse" then "then"
    keys "keys" values "values" union "union" intersect "intersect"
    abs "abs" signum "signum" pow "pow" abs_diff "abs_diff" count_ones "count_ones" leading_zeros "leading_zeros" trailing_zeros "trailing_zeros" is_power_of_two "is_power_of_two" is_negative "is_negative"
    checked_add "checked_add" checked_sub "checked_sub" checked_mul "checked_mul" overflowing_add "overflowing_add" overflowing_sub "overflowing_sub" overflowing_mul "overflowing_mul" carrying_add "carrying_add" borrowing_sub "borrowing_sub" mul_wide "mul_wide"
    rotate_left "rotate_left" rotate_right "rotate_right" kib "kib" mib "mib" gib "gib" bit_width "bit_width" swap_bytes "swap_bytes"
    max_value "max_value" min_value "min_value" MAX "MAX" MIN "MIN" from_int "from_int" is_signed "is_signed"
    sqrt "sqrt" floor "floor" ceil "ceil" trunc "trunc" fract "fract" is_nan "is_nan" is_finite "is_finite" to_bits "to_bits" from_bits "from_bits"
    new "new" with_capacity "with_capacity" from_str "from_str" from_utf8 "from_utf8" from_iter "from_iter" from "from" default "default" empty "empty"
    ident "ident" str "str" int "int" string "string" vec_repeat "vec_repeat" vec_with_len "vec_with_len" once "once" successors "successors" panic "panic"
    raw "raw" to "to" part "part" parts "parts" none "none" is "is" span "span" text "text" has "has" attr "attr" fields "fields" name "name" rest "rest" at_end "at_end" peek_at "peek_at" error "error" code "code" close "close" offset "offset" locate "locate"
    here "here" named "named" of "of" items "items" with_name "with_name" with_body "with_body" with_result "with_result" add_needs "add_needs" add_fails "add_fails" add_requires "add_requires" add_ensures "add_ensures"
    add_param "add_param" add_field "add_field" add_item "add_item" add_attr "add_attr" without_attr "without_attr" without_contracts "without_contracts" beside "beside" marked "marked" uses "uses" list "list" gap "gap" laid_out "laid_out" spaced_freely "spaced_freely";
    push "push" pop "pop" insert "insert" remove "remove" swap_remove "swap_remove" clear "clear" truncate "truncate" extend "extend" append "append" extend_iter "extend_iter" resize "resize" retain "retain" dedup "dedup"
    drain_front "drain_front" swap "swap" fill "fill" sort "sort" sort_by "sort_by" sort_by_key "sort_by_key" reserve "reserve" copy_from "copy_from"
    push_str "push_str" push_byte "push_byte" insert_str "insert_str" into_bytes "into_bytes" write "write" byte "byte" char "char"
    take "take" replace "replace" update "update" change "change" next "next" peek "peek" next_if "next_if"
    expr "expr" literal "literal" block "block" ty "ty" pattern "pattern" item "item" eat "eat" until "until" tokens "tokens" place "place" expect "expect" group "group" skip_to "skip_to"
}

static BY_NAME: LazyLock<FxHashMap<Symbol, Nat>> = LazyLock::new(|| NAMES.iter().map(|(n, s)| (Symbol::intern(s), *n)).collect());

pub fn of_intrinsic(name: &str) -> Option<Nat> {
    Some(match name {
        "add_overflow" => Nat::overflowing_add,
        "sub_overflow" => Nat::overflowing_sub,
        "mul_overflow" => Nat::overflowing_mul,
        "add_carry" => Nat::carrying_add,
        "sub_borrow" => Nat::borrowing_sub,
        "mul_wide" => Nat::mul_wide,
        "clz" => Nat::leading_zeros,
        "ctz" => Nat::trailing_zeros,
        "popcnt" => Nat::count_ones,
        "rotl" => Nat::rotate_left,
        "rotr" => Nat::rotate_right,
        _ => return None,
    })
}
fn name_of(n: Nat) -> Symbol {
    NAMES.iter().find(|(m, _)| *m == n).map_or(sym::EMPTY, |(_, s)| Symbol::intern(s))
}
pub fn find(name: Symbol) -> Nat {
    BY_NAME.get(&name).copied().unwrap_or(Nat::Unknown)
}
impl Nat {
    pub fn known(self) -> bool {
        self != Nat::Unknown
    }
    pub fn mutates(self) -> bool {
        self > Nat::FIRST_MUTATOR || self == Nat::reverse_order || self == Nat::rotate_left || self == Nat::rotate_right || self == Nat::rest || self == Nat::ident
    }
}
pub fn function(world: &World, r: ItemRef) -> Option<Nat> {
    if !world.module_of(r).name.starts_with("std.") {
        return None;
    }
    let n = find(world.item(r).name.sym);
    matches!(n, Nat::max | Nat::min | Nat::replace | Nat::swap | Nat::take | Nat::panic | Nat::to_string | Nat::vec_repeat | Nat::once | Nat::repeat).then_some(n)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StaticTy {
    None,
    Adt(AdtId),
    Int(IntTy),
    Float(FloatTy),
    Bool,
    Char,
    Str,
    Vec,
    Map,
    Set,
    Code,
    Tokens,
    Parser,
    Type,
    Span,
    Item,
    Module,
    Package,
}
impl StaticTy {
    pub fn builtin(s: &str) -> Option<StaticTy> {
        Some(match s {
            "bool" => StaticTy::Bool,
            "char" => StaticTy::Char,
            "str" | "String" => StaticTy::Str,
            "Vec" => StaticTy::Vec,
            "Map" => StaticTy::Map,
            "Set" => StaticTy::Set,
            "Code" => StaticTy::Code,
            "Tokens" => StaticTy::Tokens,
            "Parser" => StaticTy::Parser,
            "Type" => StaticTy::Type,
            "Span" => StaticTy::Span,
            "Item" => StaticTy::Item,
            "Module" => StaticTy::Module,
            "Package" => StaticTy::Package,
            _ if let Some(f) = FloatTy::named(s) => StaticTy::Float(f),
            _ => StaticTy::Int(IntTy::named(s)?),
        })
    }
    pub fn name(self, world: &World) -> &'static str {
        match self {
            StaticTy::None => "",
            StaticTy::Adt(a) => world.adt(a).name.as_str(),
            StaticTy::Int(i) => i.name(),
            StaticTy::Float(f) => f.name(),
            StaticTy::Bool => "bool",
            StaticTy::Char => "char",
            StaticTy::Str => "str",
            StaticTy::Vec => "Vec",
            StaticTy::Map => "Map",
            StaticTy::Set => "Set",
            StaticTy::Code => "Code",
            StaticTy::Tokens => "Tokens",
            StaticTy::Parser => "Parser",
            StaticTy::Type => "Type",
            StaticTy::Span => "Span",
            StaticTy::Item => "Item",
            StaticTy::Module => "Module",
            StaticTy::Package => "Package",
        }
    }
    pub fn head(self, world: &World) -> Option<Head> {
        match self {
            StaticTy::None => None,
            StaticTy::Adt(a) => Some(Head::Adt(a)),
            _ => {
                let name = Symbol::intern(self.name(world));
                Some(world.std_head(name))
            }
        }
    }
    pub fn prefix(self, world: &World) -> String {
        if self == StaticTy::None { String::new() } else { format!("{}.", self.name(world)) }
    }
}

enum Pat<'a> {
    Char(char),
    Str(&'a str),
}
impl Pat<'_> {
    fn of(v: &Value) -> Option<Pat<'_>> {
        match v {
            Value::Char(c) => char::from_u32(*c).map(Pat::Char),
            Value::Str(s) => Some(Pat::Str(s.as_str())),
            _ => None,
        }
    }
    fn len(&self) -> usize {
        match self {
            Pat::Char(c) => c.len_utf8(),
            Pat::Str(s) => s.len(),
        }
    }
    fn find(&self, t: &str) -> Option<usize> {
        match self {
            Pat::Char(c) => t.find(*c),
            Pat::Str(s) => t.find(s),
        }
    }
    fn rfind(&self, t: &str) -> Option<usize> {
        match self {
            Pat::Char(c) => t.rfind(*c),
            Pat::Str(s) => t.rfind(s),
        }
    }
    fn starts(&self, t: &str) -> bool {
        match self {
            Pat::Char(c) => t.starts_with(*c),
            Pat::Str(s) => t.starts_with(s),
        }
    }
    fn ends(&self, t: &str) -> bool {
        match self {
            Pat::Char(c) => t.ends_with(*c),
            Pat::Str(s) => t.ends_with(s),
        }
    }
}

fn payload(v: &Value) -> Option<Value> {
    match v {
        Value::Enum(Variant { fields: Some(p), .. }) => Some(p[0].clone()),
        _ => None,
    }
}
fn same_type(a: Int, b: Int) -> (i128, i128, IntTy) {
    let ty = if a.ty == IntTy::Lit { b.ty } else { a.ty };
    let of = |x: Int| if x.ty == IntTy::Lit { ty.truncate(x.wide()) } else { x.wide() };
    (of(a), of(b), ty)
}
fn differing(v: &Value) -> IntTys {
    if let Value::Int(i) = v && i.ty == IntTy::Lit { i.differs_in.and(IntTys::too_small(i.wide())) } else { IntTys::NONE }
}
fn arg(a: &[Value], i: usize) -> Value {
    a.get(i).cloned().unwrap_or(Value::Unit)
}
fn tuple(v: Vec<Value>) -> Value {
    Value::Tuple(Rc::new(v))
}
fn space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r' | '\x0b' | '\x0c')
}

impl Evaluator<'_> {
    pub fn native(&mut self, n: Nat, v: &Value, a: &mut Vec<Value>) -> R<Option<Value>> {
        if n == Nat::Unknown {
            return Ok(None);
        }
        let own = match v {
            Value::Str(s) => self.native_str(n, s, a)?,
            Value::List(l) => self.native_list(n, l, a)?,
            Value::Int(i) if i.ty == IntTy::Lit => {
                let differs_in = a.iter().fold(differing(v), |all, x| all.and(differing(x)));
                self.native_int(n, *i, a)?.map(|r| if let Value::Int(r @ Int { ty: IntTy::Lit, .. }) = r { Value::open(r.wide(), differs_in.and(IntTys::too_small(r.wide()))) } else { r })
            }
            Value::Int(i) => self.native_int(n, *i, a)?,
            Value::Float(f) => native_float(n, *f),
            Value::Char(c) => self.native_char(n, *c, a)?,
            Value::Enum(e) if e.adt == AdtId::OPTION || e.adt == AdtId::RESULT => self.native_option(n, e, a)?,
            Value::Enum(e) if e.adt == AdtId::ORDERING => match n {
                Nat::reverse_order => Some(Value::ordering(match e.name {
                    sym::LESS => Ordering::Greater,
                    sym::GREATER => Ordering::Less,
                    _ => Ordering::Equal,
                })),
                Nat::then => Some(if e.name == sym::EQUAL { arg(a, 0) } else { v.clone() }),
                _ => None,
            },
            Value::Map(m) => self.native_map(n, m, a)?,
            Value::Set(m) => self.native_set(n, m, a)?,
            Value::Struct(r) if r.adt == AdtId::RANGE => self.native_range(n, r, a)?,
            Value::Iter(_) => self.native_iter(n, v, a)?,
            Value::Code(c) => match n {
                Nat::is_empty => Some(Value::Bool(c.is_empty())),
                Nat::span => Some(Value::Span(self.code_span(c))),
                Nat::at => match arg(a, 0) {
                    Value::Span(s) => Some(Value::Code(crate::quote::located(c, s))),
                    _ => return self.trapped("`at` needs a span"),
                },
                _ => None,
            },
            Value::Tokens(t) => match self.native_meta(n, v, a)? {
                Some(r) => Some(r),
                None => {
                    self.charge(t.items().len() * 48)?;
                    let l = List::new(t.items().iter().map(|t| Value::Token(Rc::new(*t))).collect());
                    self.native_list(n, &l, a)?
                }
            },
            Value::Span(s) if n == Nat::to => match arg(a, 0) {
                Value::Span(e) if !e.is_none() && !s.is_none() => Some(Value::Span(s.to(e))),
                _ => Some(v.clone()),
            },
            Value::Span(s) if n == Nat::part => {
                let (from, to) = (self.size(&arg(a, 0))? as u32, self.size(&arg(a, 1))? as u32);
                let len = s.hi - s.lo;
                Some(Value::Span(if s.is_none() { *s } else { Span::new(s.lo + from.min(len), s.lo + to.min(len)) }))
            }
            Value::Token(_) | Value::Parser(_) | Value::Type(_) | Value::Field(_) | Value::VariantInfo(_) | Value::Attr(_) | Value::Span(_) | Value::Item(_) | Value::Param(_) | Value::Module(_) => self.native_meta(n, v, a)?,
            _ => None,
        };
        if own.is_some() {
            return Ok(own);
        }
        Ok(Some(match n {
            Nat::clone | Nat::as_view => v.clone(),
            Nat::eq => Value::Bool(self.equal(v, &arg(a, 0))?),
            Nat::ne => Value::Bool(!self.equal(v, &arg(a, 0))?),
            Nat::cmp => Value::ordering(self.compare(v, &arg(a, 0))?),
            Nat::lt => Value::Bool(self.less(v, &arg(a, 0))?),
            Nat::le => return self.binary(BinOp::Le, v.clone(), arg(a, 0)).map(Some),
            Nat::gt => Value::Bool(self.less(&arg(a, 0), v)?),
            Nat::ge => return self.binary(BinOp::Ge, v.clone(), arg(a, 0)).map(Some),
            Nat::max if a.len() == 1 => self.larger(v.clone(), a.remove(0))?,
            Nat::min if a.len() == 1 => self.smaller(v.clone(), a.remove(0))?,
            Nat::clamp => {
                let raised = self.larger(v.clone(), arg(a, 0))?;
                self.smaller(raised, arg(a, 1))?
            }
            Nat::to_string => {
                let mut s = String::new();
                self.display(&mut s, v)?;
                Value::str(s)
            }
            _ => return Ok(None),
        }))
    }

    fn less(&mut self, a: &Value, b: &Value) -> R<bool> {
        Ok(matches!(self.binary(BinOp::Lt, a.clone(), b.clone())?, Value::Bool(true)))
    }
    fn alike(&mut self, a: Value, b: Value) -> R<(Value, Value)> {
        Ok(match (&a, &b) {
            (Value::Int(x), Value::Int(y)) if x.ty == IntTy::Lit => (self.coerce(a, &TyLite::Int(y.ty))?, b),
            (Value::Int(x), Value::Int(y)) if y.ty == IntTy::Lit => {
                let t = TyLite::Int(x.ty);
                (a, self.coerce(b, &t)?)
            }
            (Value::Float(x), Value::Float(y)) if x.ty == FloatTy::Lit => (self.coerce(a, &TyLite::Float(y.ty))?, b),
            (Value::Float(x), Value::Float(y)) if y.ty == FloatTy::Lit => {
                let t = TyLite::Float(x.ty);
                (a, self.coerce(b, &t)?)
            }
            _ => (a, b),
        })
    }
    fn larger(&mut self, a: Value, b: Value) -> R<Value> {
        let (a, b) = self.alike(a, b)?;
        Ok(if self.less(&a, &b)? { b } else { a })
    }
    fn smaller(&mut self, a: Value, b: Value) -> R<Value> {
        let (a, b) = self.alike(a, b)?;
        Ok(if self.less(&b, &a)? { b } else { a })
    }

    fn pat<'a>(&mut self, v: &'a Value) -> R<Pat<'a>> {
        match Pat::of(v) {
            Some(p) => Ok(p),
            None => {
                let what = v.describe();
                self.trapped(format!("expected a str or a char to search for, found {what}"))
            }
        }
    }
    fn native_str(&mut self, n: Nat, s: &Str, a: &mut [Value]) -> R<Option<Value>> {
        let t = s.as_str();
        if !matches!(n, Nat::len | Nat::is_empty | Nat::bytes | Nat::to_string | Nat::as_str | Nat::clone | Nat::starts_with | Nat::ends_with) {
            self.burn(t.len() / 16)?;
        }
        Ok(Some(match n {
            Nat::len => Value::usize(t.len()),
            Nat::is_empty => Value::Bool(t.is_empty()),
            Nat::to_string | Nat::as_str | Nat::clone => Value::Str(s.clone()),
            Nat::bytes | Nat::into_bytes => {
                Value::List(self.bytes_of(s)?)
            }
            Nat::at | Nat::get => {
                let i = self.size(&arg(a, 0))?;
                Value::option(t.as_bytes().get(i).map(|b| Value::typed(*b as i128, IntTy::U8)))
            }
            Nat::chars => Value::Iter(shared(IterState::Chars(s.clone(), 0, false))),
            Nat::char_indices => Value::Iter(shared(IterState::Chars(s.clone(), 0, true))),
            Nat::chars_rev => self.iterate(Value::list(t.chars().rev().map(|c| Value::Char(c as u32)).collect()))?,
            Nat::char_count => Value::usize(t.chars().count()),
            Nat::first_char => Value::option(t.chars().next().map(|c| Value::Char(c as u32))),
            Nat::last_char => Value::option(t.chars().next_back().map(|c| Value::Char(c as u32))),
            Nat::first_chars => {
                let k = self.size(&arg(a, 0))?;
                let end = t.char_indices().nth(k).map_or(t.len(), |x| x.0);
                Value::Str(s.sub(0, end))
            }
            Nat::split => {
                let sep = arg(a, 0);
                let p = self.pat(&sep)?;
                let limit = match a.get(1) {
                    Some(l) => self.size(l)?,
                    None => usize::MAX,
                };
                let mut out = vec![];
                let mut at = 0;
                if limit > 0 {
                    while out.len() + 1 < limit
                        && p.len() > 0
                        && let Some(i) = p.find(&t[at..])
                    {
                        out.push(Value::Str(s.sub(at, at + i)));
                        at += i + p.len();
                    }
                    out.push(Value::Str(s.sub(at, t.len())));
                }
                self.charge(out.len() * 24)?;
                self.iterate(Value::list(out))?
            }
            Nat::split_once | Nat::rsplit_once => {
                let sep = arg(a, 0);
                let p = self.pat(&sep)?;
                let at = if n == Nat::split_once { p.find(t) } else { p.rfind(t) };
                Value::option(at.map(|i| tuple(vec![Value::Str(s.sub(0, i)), Value::Str(s.sub(i + p.len(), t.len()))])))
            }
            Nat::lines => self.iterate(Value::list(t.lines().map(|l| Value::Str(s.of(l))).collect()))?,
            Nat::words => self.iterate(Value::list(t.split(space).filter(|w| !w.is_empty()).map(|w| Value::Str(s.of(w))).collect()))?,
            Nat::find | Nat::rfind | Nat::contains | Nat::count | Nat::starts_with | Nat::ends_with | Nat::strip_prefix | Nat::strip_suffix => {
                let wanted = arg(a, 0);
                let p = self.pat(&wanted)?;
                match n {
                    Nat::find => Value::option(p.find(t).map(Value::usize)),
                    Nat::rfind => Value::option(p.rfind(t).map(Value::usize)),
                    Nat::contains => Value::Bool(p.find(t).is_some()),
                    Nat::starts_with => Value::Bool(p.starts(t)),
                    Nat::ends_with => Value::Bool(p.ends(t)),
                    Nat::strip_prefix => Value::option(p.starts(t).then(|| Value::Str(s.sub(p.len(), t.len())))),
                    Nat::strip_suffix => Value::option(p.ends(t).then(|| Value::Str(s.sub(0, t.len() - p.len())))),
                    _ => Value::usize(match p {
                        Pat::Char(c) => t.matches(c).count(),
                        Pat::Str("") => 0,
                        Pat::Str(x) => t.matches(x).count(),
                    }),
                }
            }
            Nat::trim => Value::Str(s.of(t.trim_matches(space))),
            Nat::trim_start => Value::Str(s.of(t.trim_start_matches(space))),
            Nat::trim_end => Value::Str(s.of(t.trim_end_matches(space))),
            Nat::to_upper => Value::str(t.to_ascii_uppercase()),
            Nat::to_lower => Value::str(t.to_ascii_lowercase()),
            Nat::eq_ignore_case => Value::Bool(matches!(&arg(a, 0), Value::Str(o) if o.as_str().eq_ignore_ascii_case(t))),
            Nat::replace => {
                let (old, new) = (arg(a, 0), arg(a, 1));
                let Value::Str(new) = &new else { return self.trapped("`replace` needs a str") };
                let out = match self.pat(&old)? {
                    Pat::Char(c) => t.replace(c, new.as_str()),
                    Pat::Str("") => t.to_owned(),
                    Pat::Str(x) => t.replace(x, new.as_str()),
                };
                self.charge(out.len())?;
                Value::str(out)
            }
            Nat::repeat => {
                let k = self.size(&arg(a, 0))?;
                self.charge(t.len().saturating_mul(k))?;
                Value::str(t.repeat(k))
            }
            Nat::to_i8 => parse_int(t, IntTy::I8),
            Nat::to_i16 => parse_int(t, IntTy::I16),
            Nat::to_i32 => parse_int(t, IntTy::I32),
            Nat::to_i64 => parse_int(t, IntTy::I64),
            Nat::to_isize => parse_int(t, IntTy::Isize),
            Nat::to_u8 => parse_int(t, IntTy::U8),
            Nat::to_u16 => parse_int(t, IntTy::U16),
            Nat::to_u32 => parse_int(t, IntTy::U32),
            Nat::to_u64 => parse_int(t, IntTy::U64),
            Nat::to_usize => parse_int(t, IntTy::Usize),
            Nat::to_f64 => Value::option(t.parse::<f64>().ok().map(|f| Value::float(f, FloatTy::F64))),
            Nat::to_int => {
                let radix = self.size(&arg(a, 0))?;
                if !(2..=36).contains(&radix) {
                    return self.trapped("the radix must be between 2 and 36");
                }
                let ty = if let Value::Int(i) = arg(a, 1) { i.ty } else { IntTy::Lit };
                Value::option(i128::from_str_radix(t, radix as u32).ok().filter(|v| ty.holds(*v)).map(|v| Value::typed(v, ty)))
            }
            Nat::to_bool => Value::option(match t {
                "true" => Some(Value::Bool(true)),
                "false" => Some(Value::Bool(false)),
                _ => None,
            }),
            _ => return Ok(None),
        }))
    }

    fn native_char(&mut self, n: Nat, code: u32, a: &[Value]) -> R<Option<Value>> {
        let c = char::from_u32(code).unwrap_or('\0');
        Ok(Some(match n {
            Nat::is_ascii => Value::Bool(c.is_ascii()),
            Nat::is_digit => Value::Bool(c.is_ascii_digit()),
            Nat::is_ascii_alpha => Value::Bool(c.is_ascii_alphabetic()),
            Nat::is_ascii_alnum => Value::Bool(c.is_ascii_alphanumeric()),
            Nat::is_ascii_upper => Value::Bool(c.is_ascii_uppercase()),
            Nat::is_ascii_lower => Value::Bool(c.is_ascii_lowercase()),
            Nat::is_space => Value::Bool(c.is_whitespace()),
            Nat::to_ascii_upper => Value::Char(c.to_ascii_uppercase() as u32),
            Nat::to_ascii_lower => Value::Char(c.to_ascii_lowercase() as u32),
            Nat::utf8_len => Value::usize(c.len_utf8()),
            Nat::digit => {
                let radix = if a.is_empty() { 10 } else { self.size(&a[0])? as u32 };
                if !(2..=36).contains(&radix) {
                    return self.trapped("the radix must be between 2 and 36");
                }
                Value::option(c.to_digit(radix).map(|d| Value::typed(d as i128, IntTy::U32)))
            }
            _ => return Ok(None),
        }))
    }

    fn native_int(&mut self, n: Nat, i: Int, a: &mut [Value]) -> R<Option<Value>> {
        let v = i.wide();
        let ty = i.ty;
        let masked = (v & ((1i128 << ty.bits()) - 1)) as u64;
        let small = |x: u32| Value::typed(x as i128, IntTy::U32);
        Ok(Some(match n {
            Nat::abs => return self.fit(v.abs(), ty).map(Some),
            Nat::signum => Value::typed(v.signum(), ty),
            Nat::is_negative => Value::Bool(v < 0),
            Nat::count_ones => small(masked.count_ones()),
            Nat::leading_zeros => small(masked.leading_zeros() + ty.bits() - 64),
            Nat::trailing_zeros => small(masked.trailing_zeros().min(ty.bits())),
            Nat::is_power_of_two => Value::Bool(masked.is_power_of_two()),
            Nat::bit_width => small(ty.bits()),
            Nat::kib | Nat::mib | Nat::gib => {
                let by = [1i128 << 10, 1 << 20, 1 << 30][(n as usize) - (Nat::kib as usize)];
                return self.fit(v * by, IntTy::Usize).map(Some);
            }
            Nat::pow => {
                let e = self.size(&arg(a, 0))?;
                let mut r = 1i128;
                for _ in 0..e {
                    r *= v;
                    if !ty.holds(r) {
                        return self.trapped(format!("{v} to the power {e} overflows {}", ty.name()));
                    }
                    if v == 0 || v == 1 {
                        break;
                    }
                }
                Value::typed(r, ty)
            }
            Nat::rotate_left | Nat::rotate_right => {
                let bits = ty.bits() as usize;
                let k = self.size(&arg(a, 0))? % bits;
                let k = if n == Nat::rotate_left { k } else { (bits - k) % bits };
                let m = masked as u128;
                Value::typed(ty.truncate((m << k | m >> (bits - k)) as i128), ty)
            }
            Nat::mul_wide => {
                let Value::Int(o) = arg(a, 0) else { return self.trapped("this method needs an integer") };
                let (v, w, ty) = same_type(i, o);
                let r = v.wrapping_mul(w);
                tuple(vec![Value::typed(ty.truncate(r), ty), Value::typed(ty.truncate(r >> ty.bits()), ty)])
            }
            Nat::abs_diff | Nat::checked_add | Nat::checked_sub | Nat::checked_mul | Nat::overflowing_add | Nat::overflowing_sub | Nat::overflowing_mul | Nat::carrying_add | Nat::borrowing_sub => {
                let Value::Int(o) = arg(a, 0) else { return self.trapped("this method needs an integer") };
                let (v, w, ty) = same_type(i, o);
                let carried = matches!(arg(a, 1), Value::Bool(true)) as i128;
                let r = match n {
                    Nat::carrying_add => v + w + carried,
                    Nat::borrowing_sub => v - w - carried,
                    Nat::abs_diff => return Ok(Some(Value::typed((v - w).abs(), IntTy::U64))),
                    Nat::checked_add | Nat::overflowing_add => v + w,
                    Nat::checked_sub | Nat::overflowing_sub => v - w,
                    _ => v.wrapping_mul(w),
                };
                if matches!(n, Nat::checked_add | Nat::checked_sub | Nat::checked_mul) {
                    Value::option(ty.holds(r).then(|| Value::typed(r, ty)))
                } else {
                    tuple(vec![Value::typed(ty.truncate(r), ty), Value::Bool(!ty.holds(r))])
                }
            }
            _ => return Ok(None),
        }))
    }
    fn fit(&mut self, v: i128, ty: IntTy) -> R<Value> {
        if !ty.holds(v) {
            return self.trapped(format!("{v} overflows {}", ty.name()));
        }
        Ok(Value::typed(v, ty))
    }

    fn native_option(&mut self, n: Nat, e: &Variant, a: &mut Vec<Value>) -> R<Option<Value>> {
        let option = e.adt == AdtId::OPTION;
        let good = if option { e.fields.is_some() } else { e.name == sym::OK };
        let me = Value::Enum(e.clone());
        let inside = payload(&me);
        let wrap = |v: Value| Value::Enum(Variant { adt: e.adt, name: e.name, fields: Some(Rc::new(vec![v])) });
        Ok(Some(match n {
            Nat::is_some | Nat::is_ok => Value::Bool(good),
            Nat::is_none | Nat::is_err => Value::Bool(!good),
            Nat::unwrap => match inside {
                Some(v) if good => v,
                Some(v) => {
                    let shown = self.debug(&v);
                    return self.trapped(format!("unwrap on Err({shown})"));
                }
                None => return self.trapped("unwrap on None"),
            },
            Nat::or if good => inside.unwrap(),
            Nat::or => arg(a, 0),
            Nat::or_else if good => inside.unwrap(),
            Nat::or_else => {
                let args = if option { vec![] } else { inside.into_iter().collect() };
                self.call_value(&arg(a, 0), args)?
            }
            Nat::or_default if good => inside.unwrap(),
            Nat::or_default => return self.trapped("`or_default` is not available at compile time; use `or(value)`"),
            Nat::or_try => {
                if good { me } else { arg(a, 0) }
            }
            Nat::map if good => wrap(self.call_value(&arg(a, 0), vec![inside.unwrap()])?),
            Nat::map => me,
            Nat::map_err if good => me,
            Nat::map_err => wrap(self.call_value(&arg(a, 0), vec![inside.unwrap()])?),
            Nat::and_then if good => self.call_value(&arg(a, 0), vec![inside.unwrap()])?,
            Nat::and_then => me,
            Nat::filter => match &inside {
                Some(v) if self.test(&arg(a, 0), v)? => me,
                _ => Value::none(),
            },
            Nat::ok_or => {
                let (name, v) = if good { (sym::OK, inside.unwrap()) } else { (Symbol::intern("Err"), arg(a, 0)) };
                Value::Enum(Variant { adt: AdtId::RESULT, name, fields: Some(Rc::new(vec![v])) })
            }
            Nat::ok => Value::option(inside.filter(|_| good)),
            Nat::err => Value::option(inside.filter(|_| !good)),
            _ => return Ok(None),
        }))
    }

    fn native_list(&mut self, n: Nat, l: &List, a: &mut Vec<Value>) -> R<Option<Value>> {
        let v = l.items();
        Ok(Some(match n {
            Nat::len | Nat::capacity => Value::usize(v.len()),
            Nat::is_empty => Value::Bool(v.is_empty()),
            Nat::to_vec | Nat::as_slice | Nat::clone | Nat::collect => Value::List(l.clone()),
            Nat::at | Nat::get => {
                let i = self.size(&arg(a, 0))?;
                Value::option(v.get(i).cloned())
            }
            Nat::first => Value::option(v.first().cloned()),
            Nat::last => Value::option(v.last().cloned()),
            Nat::iter | Nat::into_iter => self.iterate(Value::List(l.clone()))?,
            Nat::rev => {
                self.charge(v.len() * 24)?;
                self.iterate(Value::list(v.iter().rev().cloned().collect()))?
            }
            Nat::windows | Nat::chunks => {
                let k = self.size(&arg(a, 0))?;
                if k == 0 {
                    return self.trapped("the size must not be zero");
                }
                let parts = if n == Nat::windows { (0..(v.len() + 1).saturating_sub(k)).map(|i| (i, i + k)).collect::<Vec<_>>() } else { (0..v.len()).step_by(k).map(|i| (i, (i + k).min(v.len()))).collect() };
                self.charge(parts.len() * 24)?;
                self.iterate(Value::list(parts.into_iter().map(|(x, y)| Value::List(l.sub(x, y))).collect()))?
            }
            Nat::split_at => {
                let i = self.size(&arg(a, 0))?;
                if i > v.len() {
                    return self.trapped(format!("index {i} is out of bounds for a list of {}", v.len()));
                }
                tuple(vec![Value::List(l.sub(0, i)), Value::List(l.sub(i, v.len()))])
            }
            Nat::split_by => {
                let mut out = vec![];
                let mut from = 0;
                for i in 0..v.len() {
                    if self.test(&arg(a, 0), &v[i])? {
                        out.push(Value::List(l.sub(from, i)));
                        from = i + 1;
                    }
                }
                out.push(Value::List(l.sub(from, v.len())));
                self.iterate(Value::list(out))?
            }
            Nat::contains => {
                self.burn(v.len() / 4)?;
                let wanted = arg(a, 0);
                Value::Bool(self.place_of(v, &wanted)?.is_some())
            }
            Nat::find if !matches!(a[..], [Value::Func(_) | Value::Closure(_)]) => {
                self.burn(v.len() / 4)?;
                let wanted = arg(a, 0);
                Value::option(self.place_of(v, &wanted)?.map(Value::usize))
            }
            Nat::starts_with | Nat::ends_with => {
                let Value::List(p) = arg(a, 0) else { return self.trapped("this method needs a list") };
                let (k, m) = (p.len(), v.len());
                Value::Bool(k <= m && self.all_equal(if n == Nat::starts_with { &v[..k] } else { &v[m - k..] }, p.items())?)
            }
            Nat::join => {
                let sep = arg(a, 0);
                return self.join(l, &sep).map(Some);
            }
            Nat::count if !a.is_empty() => {
                let wanted = arg(a, 0);
                let mut k = 0;
                for x in v {
                    k += self.equal(x, &wanted)? as usize;
                }
                Value::usize(k)
            }
            _ => {
                let me = Value::List(l.clone());
                if !matches!(n, Nat::max | Nat::min | Nat::clamp) && self.find_method(&me, name_of(n)).is_none() {
                    return self.native_iter(n, &me, a);
                }
                return Ok(None);
            }
        }))
    }
    fn place_of(&mut self, items: &[Value], wanted: &Value) -> R<Option<usize>> {
        for (i, x) in items.iter().enumerate() {
            if self.equal(x, wanted)? {
                return Ok(Some(i));
            }
        }
        Ok(None)
    }
    fn join(&mut self, list: &List, sep: &Value) -> R<Value> {
        let v = list.items();
        if v.is_empty() && list.code {
            return Ok(Value::Code(Code::default()));
        }
        if let Value::Str(s) = sep
            && !v.iter().any(|x| matches!(x, Value::Code(_)))
        {
            let mut out = String::new();
            for (i, x) in v.iter().enumerate() {
                if i > 0 {
                    out.push_str(s.as_str());
                }
                self.display(&mut out, x)?;
            }
            self.charge(out.len())?;
            return Ok(Value::str(out));
        }
        let (sep, ws) = match sep {
            Value::Str(s) => {
                let code = self.separator(s.as_str())?;
                let operator = matches!(code.rc.first(), Some(Piece::Quoted(t)) if dream_parse::binding_strength(t.kind) > 0);
                (code, operator)
            }
            v => (self.to_code(v)?, matches!(v, Value::Code(_))),
        };
        let is_operator = |p: Option<&Piece>| matches!(p, Some(Piece::Quoted(t)) if t.kind == dream_ast::TokenKind::Dot || dream_parse::binding_strength(t.kind) > 0);
        let between_operands = is_operator(sep.rc.first()) || is_operator(sep.rc.last());
        self.charge(v.len() * 48)?;
        let mut out = Code::default();
        for (i, x) in v.iter().enumerate() {
            let x = self.to_code(x)?;
            if sep.is_empty() {
                out.append(x);
                continue;
            }
            if i > 0 {
                out.push(Piece::Code(sep.clone(), Lead { nl: false, ws }));
            }
            let lead = Lead { nl: false, ws: i > 0 };
            out.push(if between_operands { Piece::Code(x, lead) } else { Piece::Part(x, lead) });
        }
        Ok(Value::Code(self.within_limits(out)?))
    }

    fn native_map(&mut self, n: Nat, m: &Rc<Held<Map>>, a: &mut Vec<Value>) -> R<Option<Value>> {
        Ok(Some(match n {
            Nat::len => Value::usize(m.live as usize),
            Nat::is_empty => Value::Bool(m.live == 0),
            Nat::get | Nat::contains => {
                let k = self.key(&arg(a, 0))?;
                if n == Nat::get { Value::option(m.get(&k).cloned()) } else { Value::Bool(m.index.contains_key(&k)) }
            }
            Nat::iter | Nat::into_iter => self.iterate(Value::Map(m.clone()))?,
            Nat::keys => self.iterate(Value::list(m.entries.iter().flatten().map(|e| e.0.clone()).collect()))?,
            Nat::values => self.iterate(Value::list(m.entries.iter().flatten().map(|e| e.1.clone()).collect()))?,
            _ => return Ok(None),
        }))
    }
    fn native_set(&mut self, n: Nat, m: &Rc<Held<Map>>, a: &mut Vec<Value>) -> R<Option<Value>> {
        Ok(Some(match n {
            Nat::len => Value::usize(m.live as usize),
            Nat::is_empty => Value::Bool(m.live == 0),
            Nat::contains => {
                let k = self.key(&arg(a, 0))?;
                Value::Bool(m.index.contains_key(&k))
            }
            Nat::iter | Nat::into_iter => self.iterate(Value::Set(m.clone()))?,
            Nat::union | Nat::intersect => {
                let Value::Set(o) = arg(a, 0) else { return self.trapped("this method needs a set") };
                let mut out = Map::default();
                let both = m.entries.iter().chain(if n == Nat::union { &o.entries[..] } else { &[] });
                for (k, _) in both.flatten() {
                    let key = self.key(k)?;
                    if n == Nat::union || o.index.contains_key(&key) {
                        out.insert(key, k.clone(), Value::Unit);
                    }
                }
                Value::Set(Held::new(out))
            }
            _ => return Ok(None),
        }))
    }
    pub fn key(&mut self, v: &Value) -> R<Key> {
        let mut nodes = 0;
        if !v.weigh_key(&mut nodes, self.fuel) {
            self.burn(nodes as usize)?;
        }
        self.burn(nodes as usize / 8)?;
        match key_of(v) {
            Some(k) => Ok(k),
            None => {
                let what = v.describe();
                self.trapped(format!("{what} cannot be a key at compile time"))
            }
        }
    }
    fn native_range(&mut self, n: Nat, r: &Rc<Record>, a: &mut Vec<Value>) -> R<Option<Value>> {
        let me = Value::Struct(r.clone());
        let bounds = match (&r.fields[0], &r.fields[1]) {
            (Value::Int(lo), Value::Int(hi)) => Some((lo.wide(), hi.wide() + matches!(r.fields[2], Value::Bool(true)) as i128, if lo.ty == IntTy::Lit { hi.ty } else { lo.ty })),
            _ => None,
        };
        Ok(Some(match (n, bounds) {
            (Nat::len, Some((lo, hi, _))) => Value::usize((hi - lo).max(0) as usize),
            (Nat::is_empty, Some((lo, hi, _))) => Value::Bool(hi <= lo),
            (Nat::contains, _) => {
                let x = arg(a, 0);
                let above = matches!(r.fields[0], Value::Unit) || self.compare(&x, &r.fields[0])? != Ordering::Less;
                let below = match &r.fields[1] {
                    Value::Unit => true,
                    hi => match self.compare(&x, hi)? {
                        Ordering::Less => true,
                        Ordering::Equal => matches!(r.fields[2], Value::Bool(true)),
                        _ => false,
                    },
                };
                Value::Bool(above && below)
            }
            (Nat::rev, Some((lo, hi, ty))) => {
                let k = (hi - lo).max(0) as usize;
                self.charge(k.saturating_mul(24))?;
                self.iterate(Value::list((0..k as i128).map(|i| Value::typed(hi - 1 - i, ty)).collect()))?
            }
            (Nat::iter | Nat::into_iter, _) => self.iterate(me)?,
            (Nat::step_by, Some((lo, hi, ty))) => {
                let k = self.size(&arg(a, 0))?.max(1);
                Value::Iter(shared(IterState::Range { at: lo, end: Some(hi), ty, step: k as i128 }))
            }
            _ => return self.native_iter(n, &me, a),
        }))
    }

    fn native_iter(&mut self, n: Nat, v: &Value, a: &mut Vec<Value>) -> R<Option<Value>> {
        use Nat::*;
        let supported = matches!(
            n,
            map | filter | filter_map | flat_map | take | skip | take_while | skip_while | step_by | enumerate | chain | zip | inspect | peekable | iter | into_iter | count | each | fold | reduce | sum | product | min | max | min_by_key | max_by_key | any | all
                | find | position | first | last | nth | contains | collect | partition | next | peek | next_if | rev | join | dedup | len
        );
        if !supported || matches!(n, min | max) && !a.is_empty() || matches!(n, len) {
            return Ok(None);
        }
        let it = self.iterator(v.clone())?;
        let lazy = |s| Ok(Some(Value::Iter(shared(s))));
        match n {
            map => return lazy(IterState::Map(it, arg(a, 0))),
            filter => return lazy(IterState::Filter(it, arg(a, 0))),
            filter_map => return lazy(IterState::FilterMap(it, arg(a, 0))),
            flat_map => return lazy(IterState::FlatMap(it, arg(a, 0), None)),
            take => {
                let k = self.size(&arg(a, 0))?;
                return lazy(IterState::Take(it, k));
            }
            skip => {
                let k = self.size(&arg(a, 0))?;
                return lazy(IterState::Skip(it, k));
            }
            step_by => {
                let k = self.size(&arg(a, 0))?;
                return lazy(IterState::StepBy(it, k, false));
            }
            take_while => return lazy(IterState::TakeWhile(it, arg(a, 0), false)),
            skip_while => return lazy(IterState::SkipWhile(it, arg(a, 0), false)),
            enumerate => return lazy(IterState::Enumerate(it, 0)),
            chain => {
                let other = self.iterator(arg(a, 0))?;
                return lazy(IterState::Chain(it, other, false));
            }
            zip => {
                let other = self.iterator(arg(a, 0))?;
                return lazy(IterState::Zip(it, other));
            }
            peekable => return lazy(IterState::Peek(it, None)),
            iter | into_iter => return Ok(Some(Value::Iter(it))),
            next => return self.advance(&it).map(|v| Some(Value::option(v))),
            peek | next_if => {
                if !matches!(&*it.borrow(), IterState::Peek(..)) {
                    return self.trapped("call `peekable()` first");
                }
                let v = self.advance(&it)?;
                let keep = match (&v, n) {
                    (Some(x), next_if) => !self.test(&arg(a, 0), x)?,
                    _ => true,
                };
                if keep {
                    let mut s = it.borrow_mut();
                    match &mut *s {
                        IterState::Peek(_, held) => *held = Some(v.clone()),
                        s => *s = IterState::Empty,
                    }
                    if n == next_if {
                        return Ok(Some(Value::none()));
                    }
                }
                return Ok(Some(Value::option(v)));
            }
            _ => {}
        }
        let f = arg(a, 0);
        Ok(Some(match n {
            collect => {
                Value::List(self.collected(&it)?)
            }
            rev => {
                let mut v = self.drain(&it)?;
                v.reverse();
                self.iterate(Value::list(v))?
            }
            dedup => {
                let v = self.drain(&it)?;
                let v = self.without_repeats(v)?;
                self.iterate(Value::list(v))?
            }
            join => {
                let v = self.collected(&it)?;
                self.join(&v, &f)?
            }
            count => {
                let mut k = 0;
                while self.advance(&it)?.is_some() {
                    k += 1;
                }
                Value::usize(k)
            }
            each => {
                while let Some(x) = self.advance(&it)? {
                    self.call_value(&f, vec![x])?;
                }
                Value::Unit
            }
            inspect => {
                let v = self.drain(&it)?;
                for x in &v {
                    self.call_value(&f, vec![x.clone()])?;
                }
                self.iterate(Value::list(v))?
            }
            fold => {
                let mut acc = f;
                let f = arg(a, 1);
                while let Some(x) = self.advance(&it)? {
                    acc = self.call_value(&f, vec![acc, x])?;
                }
                acc
            }
            reduce => {
                let Some(mut acc) = self.advance(&it)? else { return Ok(Some(Value::none())) };
                while let Some(x) = self.advance(&it)? {
                    acc = self.call_value(&f, vec![acc, x])?;
                }
                Value::some(acc)
            }
            sum | product => {
                let op = if n == sum { BinOp::Add } else { BinOp::Mul };
                let mut acc = Value::int((n == product) as i64);
                while let Some(x) = self.advance(&it)? {
                    acc = match (acc, &x) {
                        (Value::Int(i), Value::Float(f)) => Value::float(i.bits as f64, f.ty),
                        (acc, _) => acc,
                    };
                    acc = self.binary(op, acc, x)?;
                }
                acc
            }
            min | max | min_by_key | max_by_key => {
                let mut best: Option<(Value, Value)> = None;
                while let Some(x) = self.advance(&it)? {
                    let k = if matches!(n, min | max) { x.clone() } else { self.call_value(&f, vec![x.clone()])? };
                    let better = match &best {
                        None => true,
                        Some((b, _)) => {
                            let o = self.compare(&k, b)?;
                            if matches!(n, min | min_by_key) { o == Ordering::Less } else { o == Ordering::Greater }
                        }
                    };
                    if better {
                        best = Some((k, x));
                    }
                }
                Value::option(best.map(|b| b.1))
            }
            any | all => {
                while let Some(x) = self.advance(&it)? {
                    if self.test(&f, &x)? == (n == any) {
                        return Ok(Some(Value::Bool(n == any)));
                    }
                }
                Value::Bool(n == all)
            }
            find => {
                while let Some(x) = self.advance(&it)? {
                    if self.test(&f, &x)? {
                        return Ok(Some(Value::some(x)));
                    }
                }
                Value::none()
            }
            position => {
                let mut i = 0;
                while let Some(x) = self.advance(&it)? {
                    if self.test(&f, &x)? {
                        return Ok(Some(Value::some(Value::usize(i))));
                    }
                    i += 1;
                }
                Value::none()
            }
            contains => {
                while let Some(x) = self.advance(&it)? {
                    if self.equal(&x, &f)? {
                        return Ok(Some(Value::Bool(true)));
                    }
                }
                Value::Bool(false)
            }
            first => Value::option(self.advance(&it)?),
            last => {
                let mut l = None;
                while let Some(x) = self.advance(&it)? {
                    l = Some(x);
                }
                Value::option(l)
            }
            nth => {
                let k = self.size(&f)?;
                for _ in 0..k {
                    if self.advance(&it)?.is_none() {
                        return Ok(Some(Value::none()));
                    }
                }
                Value::option(self.advance(&it)?)
            }
            partition => {
                let (mut yes, mut no) = (vec![], vec![]);
                while let Some(x) = self.advance(&it)? {
                    if self.test(&f, &x)? { yes.push(x) } else { no.push(x) }
                }
                tuple(vec![Value::list(yes), Value::list(no)])
            }
            _ => return Ok(None),
        }))
    }

    pub fn native_mut(&mut self, n: Nat, v: &mut Value, a: &mut Vec<Value>) -> R<Option<Value>> {
        let (place, len) = v.store();
        let r = self.change(n, v, a)?;
        if v.store().0 != place {
            self.burn(len)?;
        }
        Ok(r)
    }

    fn change(&mut self, n: Nat, v: &mut Value, a: &mut Vec<Value>) -> R<Option<Value>> {
        let done = Ok(Some(Value::Unit));
        match v {
            Value::List(l) => {
                let len = l.len();
                match n {
                    Nat::push => {
                        self.charge(24)?;
                        let mut x = arg(a, 0);
                        if let (Some(Value::Int(p)), Value::Int(q)) = (l.items().first(), &x)
                            && q.ty == IntTy::Lit
                            && p.ty != IntTy::Lit
                        {
                            let t = TyLite::Int(p.ty);
                            x = self.coerce(x, &t)?;
                        }
                        l.edit(|v| v.push(x));
                        return done;
                    }
                    Nat::pop => return Ok(Some(Value::option(if len == 0 { None } else { l.edit(|v| v.pop()) }))),
                    Nat::insert => {
                        let i = self.size(&arg(a, 0))?;
                        if i > len {
                            return self.trapped(format!("index {i} is out of bounds for a list of {len}"));
                        }
                        self.charge(24)?;
                        self.burn(len / 16)?;
                        l.edit(|v| v.insert(i, arg(a, 1)));
                        return done;
                    }
                    Nat::remove | Nat::swap_remove => {
                        let i = self.size(&arg(a, 0))?;
                        if i >= len {
                            return self.trapped(format!("index {i} is out of bounds for a list of {len}"));
                        }
                        self.burn(len / 16)?;
                        return Ok(Some(l.edit(|v| if n == Nat::remove { v.remove(i) } else { v.swap_remove(i) })));
                    }
                    Nat::clear => {
                        *l = List::new(vec![]);
                        return done;
                    }
                    Nat::truncate => {
                        let k = self.size(&arg(a, 0))?;
                        l.edit(|v| v.truncate(k));
                        return done;
                    }
                    Nat::extend | Nat::append | Nat::extend_iter => {
                        let other = match arg(a, 0) {
                            Value::List(o) => o,
                            o => {
                                let i = self.iterator(o)?;
                                List::new(self.drain(&i)?)
                            }
                        };
                        self.charge(other.len() * 24)?;
                        self.burn(other.len() / 8)?;
                        l.edit(|v| v.extend_from_slice(other.items()));
                        if n == Nat::append {
                            a[0] = Value::list(vec![]);
                        }
                        return done;
                    }
                    Nat::resize => {
                        let k = self.size(&arg(a, 0))?;
                        self.charge(k.saturating_sub(len).saturating_mul(24))?;
                        l.edit(|v| v.resize(k, arg(a, 1)));
                        return done;
                    }
                    Nat::retain => {
                        let mut kept = vec![];
                        for x in l.items().to_vec() {
                            if self.test(&arg(a, 0), &x)? {
                                kept.push(x);
                            }
                        }
                        *l = List::new(kept);
                        return done;
                    }
                    Nat::dedup => {
                        self.burn(len)?;
                        *l = List::new(self.without_repeats(l.items().to_vec())?);
                        return done;
                    }
                    Nat::drain_front => {
                        let k = self.size(&arg(a, 0))?;
                        if k > len {
                            return self.trapped(format!("cannot drain {k} of {len} elements"));
                        }
                        l.edit(|v| drop(v.drain(..k)));
                        return done;
                    }
                    Nat::swap => {
                        let (i, j) = (self.size(&arg(a, 0))?, self.size(&arg(a, 1))?);
                        if i >= len || j >= len {
                            return self.trapped(format!("index {} is out of bounds for a list of {len}", i.max(j)));
                        }
                        l.edit(|v| v.swap(i, j));
                        return done;
                    }
                    Nat::reverse_order => {
                        l.edit(|v| v.reverse());
                        return done;
                    }
                    Nat::rotate_left => {
                        let k = self.size(&arg(a, 0))?;
                        if k > len {
                            return self.trapped(format!("cannot rotate {len} elements by {k}"));
                        }
                        l.edit(|v| v.rotate_left(k));
                        return done;
                    }
                    Nat::rotate_right => {
                        let k = self.size(&arg(a, 0))?;
                        if k > len {
                            return self.trapped(format!("cannot rotate {len} elements by {k}"));
                        }
                        l.edit(|v| v.rotate_right(k));
                        return done;
                    }
                    Nat::fill => {
                        l.edit(|v| v.fill(arg(a, 0)));
                        return done;
                    }
                    Nat::copy_from => {
                        let Value::List(o) = arg(a, 0) else { return self.trapped("`copy_from` needs a list") };
                        if o.len() != len {
                            return self.trapped("`copy_from` needs a list of the same length");
                        }
                        *l = o;
                        return done;
                    }
                    Nat::reserve => return done,
                    Nat::sort | Nat::sort_by | Nat::sort_by_key => {
                        let f = arg(a, 0);
                        self.burn(len * 3 * (len + 1).ilog2() as usize)?;
                        let mut keyed = Vec::with_capacity(len);
                        for x in l.items() {
                            let k = if n == Nat::sort_by_key { self.call_value(&f, vec![x.clone()])? } else { x.clone() };
                            keyed.push((k, x.clone()));
                        }
                        let mut failed = None;
                        merge_sort(&mut keyed, &mut |x, y| {
                            if failed.is_some() {
                                return true;
                            }
                            let r = if n == Nat::sort_by {
                                self.call_value(&f, vec![x.0.clone(), y.0.clone()]).map(|o| match o {
                                    Value::Enum(e) => e.name != sym::GREATER,
                                    Value::Bool(b) => b,
                                    _ => true,
                                })
                            } else {
                                self.compare(&x.0, &y.0).map(|o| o != Ordering::Greater)
                            };
                            r.unwrap_or_else(|c| {
                                failed = Some(c);
                                true
                            })
                        });
                        if let Some(c) = failed {
                            return Err(c);
                        }
                        *l = List::new(keyed.into_iter().map(|p| p.1).collect());
                        return done;
                    }
                    _ => {}
                }
            }
            Value::Str(s) => match n {
                Nat::push_str | Nat::write => {
                    let Value::Str(t) = arg(a, 0) else { return self.trapped("this method needs a str") };
                    self.charge(t.len())?;
                    s.edit(|x| x.push_str(t.as_str()));
                    return done;
                }
                Nat::push | Nat::char => {
                    let Value::Char(c) = arg(a, 0) else { return self.trapped("this method needs a char") };
                    self.charge(1)?;
                    s.edit(|x| x.push(char::from_u32(c).unwrap_or('\u{fffd}')));
                    return done;
                }
                Nat::push_byte | Nat::byte => {
                    let b = self.size(&arg(a, 0))?;
                    if b >= 128 {
                        return self.trapped("only ASCII bytes can be pushed at compile time");
                    }
                    self.charge(1)?;
                    s.edit(|x| x.push(b as u8 as char));
                    return done;
                }
                Nat::pop => return Ok(Some(Value::option(s.edit(|x| x.pop()).map(|c| Value::Char(c as u32))))),
                Nat::insert_str => {
                    let i = self.size(&arg(a, 0))?;
                    let Value::Str(t) = arg(a, 1) else { return self.trapped("`insert_str` needs a str") };
                    if !s.as_str().is_char_boundary(i) {
                        return self.trapped(format!("{i} is not a valid position in the text"));
                    }
                    self.charge(t.len())?;
                    s.edit(|x| x.insert_str(i, t.as_str()));
                    return done;
                }
                Nat::clear => {
                    *s = Str::new("");
                    return done;
                }
                Nat::truncate => {
                    let k = self.size(&arg(a, 0))?.min(s.len());
                    if !s.as_str().is_char_boundary(k) {
                        return self.trapped(format!("{k} is not a valid position in the text"));
                    }
                    s.edit(|x| x.truncate(k));
                    return done;
                }
                Nat::reserve => return done,
                _ => {}
            },
            Value::Map(m) => {
                let m = Rc::make_mut(m);
                match n {
                    Nat::insert => {
                        let k = self.key(&arg(a, 0))?;
                        self.charge(MAP_ENTRY)?;
                        return Ok(Some(Value::option(m.insert(k, arg(a, 0), arg(a, 1)))));
                    }
                    Nat::remove => {
                        let k = self.key(&arg(a, 0))?;
                        return Ok(Some(Value::option(m.remove(&k))));
                    }
                    Nat::clear => {
                        **m = Map::default();
                        return done;
                    }
                    Nat::reserve => return done,
                    Nat::update | Nat::change => {
                        let k = self.key(&arg(a, 0))?;
                        let f = arg(a, a.len().saturating_sub(1));
                        if n == Nat::update && !m.index.contains_key(&k) {
                            self.charge(MAP_ENTRY)?;
                            m.insert(k.clone(), arg(a, 0), arg(a, 1));
                        }
                        let Some(slot) = m.get_mut(&k) else { return Ok(Some(Value::Bool(false))) };
                        let mut args = vec![std::mem::replace(slot, Value::Unit)];
                        let r = self.call_value_back(&f, &mut args);
                        *m.get_mut(&k).unwrap() = args.remove(0);
                        r?;
                        return Ok(Some(if n == Nat::change { Value::Bool(true) } else { Value::Unit }));
                    }
                    Nat::retain => {
                        let mut out = Map::default();
                        for (k, x) in std::mem::take(&mut **m).entries.into_iter().flatten() {
                            let Value::Bool(keep) = self.call_value(&arg(a, 0), vec![k.clone(), x.clone()])? else { return self.trapped("this closure must return a bool") };
                            if keep {
                                let key = self.key(&k)?;
                                out.insert(key, k, x);
                            }
                        }
                        **m = out;
                        return done;
                    }
                    _ => {}
                }
            }
            Value::Set(m) => {
                let m = Rc::make_mut(m);
                match n {
                    Nat::insert => {
                        let k = self.key(&arg(a, 0))?;
                        self.charge(MAP_ENTRY)?;
                        let fresh = !m.index.contains_key(&k);
                        if fresh {
                            m.insert(k, arg(a, 0), Value::Unit);
                        }
                        return Ok(Some(Value::Bool(fresh)));
                    }
                    Nat::remove => {
                        let k = self.key(&arg(a, 0))?;
                        return Ok(Some(Value::Bool(m.remove(&k).is_some())));
                    }
                    Nat::clear => {
                        **m = Map::default();
                        return done;
                    }
                    _ => {}
                }
            }
            Value::Enum(e) if e.adt == AdtId::OPTION => match n {
                Nat::take => return Ok(Some(std::mem::replace(v, Value::none()))),
                Nat::insert | Nat::replace => return Ok(Some(std::mem::replace(v, Value::some(arg(a, 0))))),
                _ => {}
            },
            Value::Tokens(_) | Value::Parser(_) => {
                if let Some(r) = self.parse_native(n, v, a)? {
                    return Ok(Some(r));
                }
            }
            _ => {}
        }
        let v = v.clone();
        self.native(n, &v, a)
    }

    fn reader(&self, at: Span, path: &str) -> Option<FileId> {
        let sources = self.world.sm;
        let module = |f: FileId| &sources.file(f).module[..];
        let file_of = |m: ModId| Some(self.world.asts[m.0 as usize].file.0).filter(|f| (f.0 as usize) < sources.files.len());
        let running = self.running.and_then(file_of).filter(|f| !module(*f).starts_with("std."));
        let place = Span::new(at.lo & !QUOTED, at.hi & !QUOTED);
        let written = if at.is_none() { None } else { sources.writer(place.lo) };
        let is_literal = || running.is_none() || sources.written(place).strip_prefix('"').and_then(|t| t.strip_suffix('"')) == Some(path);
        match running {
            Some(own) if written.is_some_and(|w| sources.packages.number_of(module(w)) != sources.packages.number_of(module(own))) && !is_literal() => running,
            Some(own) if written.is_none() => Some(own),
            _ => written.or_else(|| file_of(self.here)),
        }
    }
    fn package(&mut self, n: Nat, a: &[Value]) -> R<Option<Value>> {
        let Some(Value::Str(path)) = a.first() else { return Ok(None) };
        let span = match a.get(1) {
            Some(Value::Span(s)) => *s,
            _ => Span::NONE,
        };
        let sources = self.world.sm;
        let reader = self.reader(span, path.as_str());
        let (package, source) = sources.files_for(reader);
        let source = source.as_path();
        let answer = match n {
            Nat::text => package.text(source, path.as_str()).map(|t| Value::str(std::str::from_utf8(&t[..]).expect("text was checked"))),
            Nat::bytes => package.bytes(source, path.as_str()).map(|b| Value::list(b.iter().map(|b| Value::typed(*b as i128, IntTy::U8)).collect())),
            Nat::list => package.list(source, path.as_str()).map(|names| Value::list(names.iter().map(|n| Value::str(n.as_str())).collect())),
            Nat::has => package.has(source, path.as_str()).map(Value::Bool),
            Nat::tokens | Nat::place => {
                let bytes = match package.text(source, path.as_str()) {
                    Ok(bytes) => bytes,
                    Err(message) => return self.refused(span, message),
                };
                let text = std::str::from_utf8(&bytes).expect("text was checked");
                let of = reader.map_or("", |f| &sources.file(f).module);
                let shown = package.shown(source, path.as_str());
                let shown: std::path::PathBuf = match sources.packages.member_of(of).filter(|m| m.kept().is_some()) {
                    Some(m) => m.shown(&shown.to_string_lossy()).into(),
                    None => dream_base::system::shown(&shown).into(),
                };
                let base = match sources.place_in_texts(&shown, of, text) {
                    Some(base) => base,
                    None if !sources.has_room_for(text) => return self.refused(span, format!("the files that macros take tokens from are larger than {} bytes together", MADE - TEXTS)),
                    None => {
                        self.wants_a_text = true;
                        self.world.want(shown, of.to_owned(), text.into());
                        sources.end_of_texts()
                    }
                };
                self.charge(text.len())?;
                if n == Nat::place {
                    return Ok(Some(Value::Span(Span::new(base, base + text.len() as u32))));
                }
                return self.tokens_at(text, base, None).map(Some);
            }
            _ => return Ok(None),
        };
        match answer {
            Ok(v) => {
                let size = match &v {
                    Value::Str(s) => s.as_str().len(),
                    Value::List(l) => l.items().len() * std::mem::size_of::<Value>(),
                    _ => 0,
                };
                self.charge(size)?;
                Ok(Some(v))
            }
            Err(message) => self.refused(span, message),
        }
    }
    fn refused<T>(&mut self, at: Span, message: String) -> R<T> {
        self.trap = Some(Diag::error("E0318", at, message));
        Err(Ctl::Trap)
    }
    fn tokens_of(&mut self, text: &str, at: Span) -> R<Value> {
        let place = Span::new(at.lo & !QUOTED, at.hi & !QUOTED);
        let place = self.world.sm.in_texts(place).unwrap_or(place);
        let shown = self.world.sm.text(place);
        let hashes = shown.strip_prefix('r').map_or(0, |s| s.len() - s.trim_start_matches('#').len());
        let front = if shown.starts_with('"') { 1 } else { hashes + 2 };
        let is_inside = || shown.starts_with(['"', 'r']) && shown.get(front..shown.len().saturating_sub(hashes + 1)) == Some(text);
        match shown {
            _ if place.is_none() || shown.is_empty() => self.tokens_at(text, 0, Some(at)),
            _ if shown == text => self.tokens_at(text, place.lo, None),
            _ if is_inside() => self.tokens_at(text, place.lo + front as u32, None),
            _ => self.tokens_at(text, 0, Some(at)),
        }
    }
    fn tokens_at(&mut self, text: &str, base: u32, at: Option<Span>) -> R<Value> {
        self.burn(text.len() / 4)?;
        self.charge(text.len() / 2 * std::mem::size_of::<Token>())?;
        let mut lexed = dream_parse::lexer::lex(text, base);
        if let Some(d) = lexed.diags.into_iter().find(Diag::is_error) {
            self.trap = Some(match at {
                Some(at) => Diag { span: at, labels: vec![], fix: vec![], ..d },
                None => d,
            });
            return Err(Ctl::Trap);
        }
        lexed.tokens.pop();
        let n = lexed.tokens.len();
        if let Some(at) = at {
            lexed.tokens.iter_mut().for_each(|t| (t.lo, t.hi) = (at.lo, at.hi));
        }
        link_brackets(&mut lexed.tokens, 0..n);
        let end = base + text.len() as u32;
        let end = at.unwrap_or(Span::new(end, end + 1));
        let text = if at.is_some() { TokenText::apart(lexed.tokens, end) } else { TokenText::new(lexed.tokens, end) };
        Ok(Value::Tokens(Tokens { rc: Rc::new(text), lo: 0, hi: n as u32 }))
    }

    pub fn native_static(&mut self, ty: StaticTy, n: Nat, a: &mut Vec<Value>) -> R<Option<Value>> {
        Ok(Some(match (ty, n) {
            (StaticTy::None, Nat::max | Nat::min) if a.len() == 2 => {
                let (first, second) = (a.remove(0), a.remove(0));
                if n == Nat::max { self.larger(first, second)? } else { self.smaller(first, second)? }
            }
            (StaticTy::None, Nat::panic) => {
                let text = match arg(a, 0) {
                    Value::Str(s) => s.as_str().to_owned(),
                    _ => String::new(),
                };
                return self.trapped(format!("the macro panicked: {text}"));
            }
            (StaticTy::None, Nat::to_string) => {
                let mut s = String::new();
                self.display(&mut s, &arg(a, 0))?;
                Value::str(s)
            }
            (StaticTy::None, Nat::swap) if a.len() == 2 => {
                a.swap(0, 1);
                Value::Unit
            }
            (StaticTy::None, Nat::replace) if a.len() == 2 => {
                let new = a[1].clone();
                std::mem::replace(&mut a[0], new)
            }
            (StaticTy::None, Nat::take) if a.len() == 1 => {
                let empty = match &a[0] {
                    Value::List(_) => Value::list(vec![]),
                    Value::Str(_) => Value::str(""),
                    Value::Map(_) => Value::Map(Default::default()),
                    Value::Set(_) => Value::Set(Default::default()),
                    Value::Enum(e) if e.adt == AdtId::OPTION => Value::none(),
                    Value::Int(i) => Value::typed(0, i.ty),
                    Value::Code(_) => Value::Code(Code::default()),
                    v => {
                        let what = v.describe();
                        return self.trapped(format!("`take` cannot make a default for {what} at compile time"));
                    }
                };
                std::mem::replace(&mut a[0], empty)
            }
            (StaticTy::None, Nat::vec_repeat) => {
                let k = self.size(&arg(a, 1))?;
                self.charge(k.saturating_mul(24))?;
                Value::list(vec![arg(a, 0); k])
            }
            (StaticTy::None, Nat::once) => self.iterate(Value::list(vec![arg(a, 0)]))?,
            (StaticTy::Int(t), Nat::max_value | Nat::MAX) => Value::typed(t.max(), t),
            (StaticTy::Int(t), Nat::min_value | Nat::MIN) => Value::typed(t.min(), t),
            (StaticTy::Int(t), Nat::bit_width) => Value::typed(t.bits() as i128, IntTy::U32),
            (StaticTy::Int(t), Nat::is_signed) => Value::Bool(t.signed()),
            (StaticTy::Int(t), Nat::default) => Value::typed(0, t),
            (StaticTy::Int(t), Nat::from_int | Nat::from) => match arg(a, 0) {
                Value::Int(i) => Value::typed(t.truncate(i.wide()), t),
                Value::Char(c) => Value::typed(c as i128, t),
                _ => return Ok(None),
            },
            (StaticTy::Float(t), Nat::from_bits) => match arg(a, 0) {
                Value::Int(i) => Value::float(
                    match t {
                        FloatTy::F16 => dream_base::half::to_f64(i.bits as u16),
                        FloatTy::F32 => f32::from_bits(i.bits as u32) as f64,
                        _ => f64::from_bits(i.bits as u64),
                    },
                    t,
                ),
                _ => return Ok(None),
            },
            (StaticTy::Char, Nat::from_u32) => {
                let c = self.size(&arg(a, 0))?;
                Value::option(char::from_u32(c as u32).map(|c| Value::Char(c as u32)))
            }
            (StaticTy::Vec | StaticTy::Str | StaticTy::Map | StaticTy::Set, Nat::new | Nat::with_capacity | Nat::default) => match ty {
                StaticTy::Vec => Value::list(vec![]),
                StaticTy::Str => Value::str(""),
                StaticTy::Map => Value::Map(Default::default()),
                _ => Value::Set(Default::default()),
            },
            (StaticTy::Str, Nat::from_str | Nat::from) => arg(a, 0),
            (StaticTy::Str, Nat::from_utf8) => {
                let Value::List(l) = arg(a, 0) else { return Ok(None) };
                let bytes: Vec<u8> = l.items().iter().map(|b| if let Value::Int(i) = b { i.bits as u8 } else { 0 }).collect();
                Value::option(String::from_utf8(bytes).ok().map(Value::str))
            }
            (StaticTy::Vec, Nat::from_iter | Nat::from) => {
                let i = self.iterator(arg(a, 0))?;
                Value::list(self.drain(&i)?)
            }
            (StaticTy::Map | StaticTy::Set, Nat::from_iter) => {
                let i = self.iterator(arg(a, 0))?;
                let mut m = Map::default();
                while let Some(x) = self.advance(&i)? {
                    self.charge(MAP_ENTRY)?;
                    let (k, v) = match (&x, ty) {
                        (Value::Tuple(t), StaticTy::Map) if t.len() == 2 => (t[0].clone(), t[1].clone()),
                        _ => (x, Value::Unit),
                    };
                    let key = self.key(&k)?;
                    m.insert(key, k, v);
                }
                if ty == StaticTy::Map { Value::Map(Held::new(m)) } else { Value::Set(Held::new(m)) }
            }
            (StaticTy::Code, Nat::empty | Nat::new | Nat::default) => Value::Code(Code::default()),
            (StaticTy::Code, Nat::ident | Nat::name | Nat::str | Nat::string | Nat::int | Nat::from | Nat::bytes) => {
                let v = arg(a, 0);
                return self.make_code(n, v).map(Some);
            }
            (StaticTy::Parser, Nat::new) => match arg(a, 0) {
                Value::Tokens(t) => Value::Parser(Rc::new(t)),
                Value::Parser(p) => Value::Parser(p),
                _ => return self.trapped("a Parser is made from Tokens: `Package.tokens(path)` gives those of a file, `Tokens.of(text, at)` those of a text"),
            },
            (StaticTy::Module, Nat::here) => return Ok(self.module_value(None)),
            (StaticTy::Module, Nat::named) => {
                let Value::Str(name) = arg(a, 0) else { return Ok(None) };
                Value::option(self.module_value(Some(name.as_str())))
            }
            (StaticTy::Package, _) => return self.package(n, a),
            (StaticTy::Tokens, Nat::of) => {
                let (Value::Str(text), Value::Span(at)) = (arg(a, 0), arg(a, 1)) else { return self.trapped("`Tokens.of` needs a text and the place where it stands") };
                return self.tokens_of(text.as_str(), at).map(Some);
            }
            (StaticTy::Item, Nat::of) => {
                let here = self.here;
                return self.item_from(&arg(a, 0), here).map(Some);
            }
            (StaticTy::Span, Nat::none) => Value::Span(dream_base::Span::NONE),
            (StaticTy::Adt(AdtId::OPTION), Nat::default) => Value::none(),
            (StaticTy::Adt(t), Nat::new) if t == AdtId::ERROR => {
                let (msg, span) = (arg(a, 0), arg(a, 1));
                Value::Struct(Rc::new(Record { adt: t, fields: vec![msg, span] }))
            }
            _ => return Ok(None),
        }))
    }
}

fn parse_int(t: &str, ty: IntTy) -> Value {
    let digits = t.strip_prefix(['+', '-']).unwrap_or(t);
    let ok = !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit());
    Value::option(t.parse::<i128>().ok().filter(|v| ok && ty.holds(*v)).map(|v| Value::typed(v, ty)))
}
fn native_float(n: Nat, f: Float) -> Option<Value> {
    let of = |v: f64| Value::float(v, f.ty);
    Some(match n {
        Nat::abs => of(f.v.abs()),
        Nat::sqrt => of(f.v.sqrt()),
        Nat::floor => of(f.v.floor()),
        Nat::ceil => of(f.v.ceil()),
        Nat::trunc => of(f.v.trunc()),
        Nat::fract => of(f.v.fract()),
        Nat::is_nan => Value::Bool(f.v.is_nan()),
        Nat::is_finite => Value::Bool(f.v.is_finite()),
        Nat::to_bits => f.bits(),
        _ => return None,
    })
}
fn merge_sort<T>(v: &mut Vec<T>, in_order: &mut dyn FnMut(&T, &T) -> bool) {
    let n = v.len();
    let mut from: Vec<u32> = (0..n as u32).collect();
    let mut to = from.clone();
    let mut run = 1;
    while run < n {
        for start in (0..n).step_by(2 * run) {
            let (middle, end) = ((start + run).min(n), (start + 2 * run).min(n));
            let (mut l, mut r) = (start, middle);
            for slot in &mut to[start..end] {
                let from_left = r == end || l < middle && in_order(&v[from[l] as usize], &v[from[r] as usize]);
                let next = if from_left { &mut l } else { &mut r };
                *slot = from[*next];
                *next += 1;
            }
        }
        std::mem::swap(&mut from, &mut to);
        run *= 2;
    }
    let mut items: Vec<Option<T>> = std::mem::take(v).into_iter().map(Some).collect();
    v.extend(from.into_iter().filter_map(|i| items[i as usize].take()));
}
