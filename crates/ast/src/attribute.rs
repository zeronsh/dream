use dream_base::{Symbol, sym};

pub const FOR_ALL: [Symbol; 16] = [sym::FOLDED, sym::LENDS, sym::PACKED, sym::OPTIONAL, sym::SYMBOL, sym::ORDERED, sym::ALIGN, sym::SAMPLED, sym::CASE, sym::INLINE, sym::COLD, sym::NOINLINE, sym::PARALLEL, sym::OVERLAPPING, sym::KEEPS, sym::CHECKED];
pub const FOR_STD: [Symbol; 13] = [sym::EXCLUSIVE, sym::NEWER_CPU, sym::RAW, sym::SHARED, sym::INTRINSIC, sym::LANG, sym::ROOT, sym::NATIVE, sym::INTERNAL, sym::SEALED, sym::MOVES, sym::NEVER_LOSES, sym::EMPTIES];

pub const FOR_TRUSTED: [Symbol; 4] = [sym::EXCLUSIVE, sym::SEALED, sym::SHARED, sym::EMPTIES];

pub const FOREIGN: Symbol = sym::FOREIGN;
pub const C_STRUCT: Symbol = sym::C_STRUCT;
pub const C_UNION: Symbol = sym::C_UNION;
pub const C_OPAQUE: Symbol = sym::C_OPAQUE;
pub const C_NUMBER: Symbol = sym::C_NUMBER;
pub const C_IMPORT: Symbol = sym::C_IMPORT;

pub const WITHOUT_ARGUMENTS: [Symbol; 13] = [sym::EXCLUSIVE, sym::FOLDED, sym::NEWER_CPU, sym::EMPTIES, sym::PACKED, sym::OPTIONAL, sym::INLINE, sym::NOINLINE, sym::COLD, sym::CHECKED, sym::PARALLEL, sym::OVERLAPPING, sym::ORDERED];

pub fn is_of_the_language(name: Symbol) -> bool {
    let known = |n: Symbol| n == sym::DERIVE || FOR_ALL.contains(&n) || FOR_STD.contains(&n);
    known(name) || name == sym::TRUSTED || name.as_str().split_once('#').is_some_and(|(base, _)| known(Symbol::intern(base)))
}
