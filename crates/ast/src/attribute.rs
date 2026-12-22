use dream_base::{Symbol, sym};

pub const FOR_ALL: [Symbol; 10] = [sym::ORDERED, sym::ALIGN, sym::SAMPLED, sym::INLINE, sym::COLD, sym::NOINLINE, sym::PARALLEL, sym::OVERLAPPING, sym::KEEPS, sym::CHECKED];
pub const FOR_STD: [Symbol; 10] = [sym::RAW, sym::SHARED, sym::INTRINSIC, sym::LANG, sym::ROOT, sym::NATIVE, sym::INTERNAL, sym::SEALED, sym::MOVES, sym::NEVER_LOSES];

pub const FOR_TRUSTED: [Symbol; 2] = [sym::SEALED, sym::SHARED];

pub const WITHOUT_ARGUMENTS: [Symbol; 7] = [sym::INLINE, sym::NOINLINE, sym::COLD, sym::CHECKED, sym::PARALLEL, sym::OVERLAPPING, sym::ORDERED];

pub fn is_of_the_language(name: Symbol) -> bool {
    let known = |n: Symbol| n == sym::DERIVE || FOR_ALL.contains(&n) || FOR_STD.contains(&n);
    known(name) || name == sym::TRUSTED || name.as_str().split_once('#').is_some_and(|(base, _)| known(Symbol::intern(base)))
}
