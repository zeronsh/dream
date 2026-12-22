struct Word {
    names: &'static [&'static str],
    advice: &'static str,
    instead: Option<&'static str>,
}

const fn word(names: &'static [&'static str], advice: &'static str, instead: Option<&'static str>) -> Word {
    Word { names, advice, instead }
}

const VALUES: &[Word] = &[
    word(&["print", "println", "puts", "echo"], "text is written with the service `Out`: `Out.println(..)`", Some("Out.println")),
    word(&["console", "fmt", "System", "stdout"], "text is written with the service `Out`: `Out.println(..)`", None),
    word(&["printf", "sprintf", "format"], "values are put into the string itself: `\"{x}\"`, or with a format `\"{x:.2}\"`", None),
    word(&["len", "length", "size"], "the length is a field: `xs.len`", None),
    word(&["str", "string"], "text is made with `\"{x}\"`, or with `x.to_string()`", None),
    word(&["int", "atoi", "parseInt", "Number"], "text is read with `text.to_i64()`, and `x as i64` converts a number", None),
    word(&["float", "parseFloat"], "text is read with `text.to_f64()`, and `x as f64` converts a number", None),
    word(&["range"], "a range is written `0..n`", None),
    word(&["append"], "a `Vec` grows with `xs.push(x)`", None),
    word(&["nil", "null", "NULL", "nullptr", "undefined"], "a value that may be missing is an `Option`, and `None` when it is", Some("None")),
    word(&["this"], "a method calls its own value `self`", Some("self")),
    word(&["True", "TRUE"], "", Some("true")),
    word(&["False", "FALSE"], "", Some("false")),
    word(&["pass"], "an empty block `{ }` does nothing", None),
    word(&["unsafe"], "there are no `unsafe` blocks: write the statements as they are", None),
    word(&["type", "typeof", "isinstance"], "the type of a value is known while compiling, so there is nothing to ask at run time; an `enum` with `match` tells several kinds apart", None),
];

const TYPES: &[Word] = &[
    word(&["int", "integer", "Integer", "long", "Int"], "integers are written with their size, for example `i64` or `usize`", None),
    word(&["number", "Number"], "write `i64` for whole numbers and `f64` for the others", None),
    word(&["string", "Str"], "use `str` for text and `String` for a growable buffer", None),
    word(&["boolean", "Boolean", "Bool"], "write `bool`", Some("bool")),
    word(&["float", "double", "float64", "Float"], "write `f64`", Some("f64")),
    word(&["float32"], "write `f32`", Some("f32")),
    word(&["int8"], "write `i8`", Some("i8")),
    word(&["int16"], "write `i16`", Some("i16")),
    word(&["int32"], "write `i32`", Some("i32")),
    word(&["int64"], "write `i64`", Some("i64")),
    word(&["byte", "uint8"], "write `u8`", Some("u8")),
    word(&["uint16"], "write `u16`", Some("u16")),
    word(&["uint32"], "write `u32`", Some("u32")),
    word(&["uint64"], "write `u64`", Some("u64")),
    word(&["uint"], "write `usize`", Some("usize")),
    word(&["rune"], "write `char`", Some("char")),
    word(&["void", "None"], "leave the result type out", None),
    word(&["HashMap", "BTreeMap", "Dict", "dict", "map", "Record"], "write `Map<K, V>`", None),
    word(&["HashSet", "BTreeSet"], "write `Set<T>`", None),
    word(&["List", "list", "Array", "ArrayList"], "write `Vec<T>` for a growable list, `[T]` for a view of one and `[T; N]` for a fixed size", None),
    word(&["any", "object", "Any", "unknown"], "every value has a known type: use a type parameter `fn name<T>(x: T)`, or an `enum` for a few kinds", None),
    word(&["error", "Error", "Exception"], "an error is a type of your own, for example `enum ReadError { Missing }`, listed after `fails`", None),
    word(&["Box", "Rc", "Arc"], "there are no boxes: values own what they contain, and a `Vec` holds parts of a recursive type", None),
];

const MEMBERS: &[Word] = &[
    word(&["length", "size", "count"], "", Some("len")),
    word(&["append", "push_back", "add"], "", Some("push")),
    word(&["toString", "to_str", "String"], "", Some("to_string")),
    word(&["includes", "has", "contains_key"], "", Some("contains")),
    word(&["toUpperCase", "to_uppercase", "upper"], "", Some("to_upper")),
    word(&["toLowerCase", "to_lowercase", "lower"], "", Some("to_lower")),
    word(&["startsWith", "startswith"], "", Some("starts_with")),
    word(&["endsWith", "endswith"], "", Some("ends_with")),
    word(&["strip"], "", Some("trim")),
    word(&["forEach", "for_each"], "loop over the items: `for x in xs { .. }`", None),
    word(&["parse"], "text is read with `.to_i64()`, `.to_f64()` and so on, which return an `Option`", None),
];

fn find(words: &'static [Word], name: &str) -> Option<(&'static str, Option<&'static str>)> {
    words.iter().find(|w| w.names.contains(&name)).map(|w| (w.advice, w.instead))
}

pub fn value(name: &str) -> Option<(&'static str, Option<&'static str>)> {
    find(VALUES, name)
}
pub fn ty(name: &str) -> Option<(&'static str, Option<&'static str>)> {
    find(TYPES, name)
}
pub fn member(name: &str) -> Option<(&'static str, Option<&'static str>)> {
    find(MEMBERS, name)
}
