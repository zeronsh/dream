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
    word(&["enumerate"], "write `xs.iter().enumerate()`", None),
    word(&["sorted", "sort"], "a list is sorted in place: `xs.sort()`", None),
    word(&["std"], "only names after `use` and the ones always in scope can be used: services like `In`, `Out`, `Fs`, `Env`, `Proc` need no path; `dream api --search WORDS` finds the rest", None),
    word(&["env", "sys", "os"], "arguments are the parameter of `main`: `fn main(args: [str])`; variables: `Env.get(\"HOME\")`; `Proc.exit(1)` ends the program", None),
    word(&["io", "stdin", "input", "readline", "Stdin", "Scanner"], "input is read through the service `In`: `In.read_all()?` or `for line in In.lines()`, in a function that `needs In`", None),
    word(&["fs", "File", "open", "ioutil"], "files are used through the service `Fs`: `Fs.read_text(path)?`, in a function that `needs Fs`", None),
    word(&["process", "exit", "quit"], "the program ends with `Proc.exit(1)`, in a function that `needs Proc`", None),
    word(&["assert_eq", "assertEqual"], "a `test` checks with `expect a == b`; other code with `if a != b { panic(\"..\") }`", None),
    word(&["HashMap", "BTreeMap", "Dict", "dict"], "", Some("Map")),
    word(&["HashSet", "BTreeSet"], "", Some("Set")),
    word(&["BinaryHeap", "PriorityQueue", "heapq"], "write `use std.collections.MinHeap` and `MinHeap.new()`", None),
    word(&["List", "ArrayList", "list"], "", Some("Vec")),
    word(&["i64", "i32", "u64", "u32", "u8", "usize", "f64"], "text is read with `text.to_i64()`, which returns an `Option`; a number is converted with `x as i64`", None),
    word(&["abs", "pow", "sqrt", "floor", "ceil", "round"], "it is a method of the number: `x.abs()`, `x.pow(2)`, `x.sqrt()`", None),
    word(&["sum", "any", "all", "zip", "map", "filter", "reversed"], "it is a method of iterators: `xs.iter().sum()`, `xs.iter().map(|x| ..)`; backwards: `xs.rev()`", None),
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
    word(&["half", "float16", "Float16"], "write `f16`", Some("f16")),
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
    word(&["HashMap", "BTreeMap", "Dict", "dict", "map", "Record"], "write `Map<K, V>`", Some("Map")),
    word(&["HashSet", "BTreeSet", "set"], "write `Set<T>`", Some("Set")),
    word(&["BinaryHeap", "PriorityQueue"], "write `use std.collections.MinHeap` and `MinHeap<T>`", None),
    word(&["VecDeque", "Deque", "Queue"], "write `use std.collections.Deque` and `Deque<T>`", None),
    word(&["List", "list", "Array", "ArrayList"], "write `Vec<T>` for a growable list, `[T]` for a view of one and `[T; N]` for a fixed size", None),
    word(&["any", "object", "Any", "unknown"], "a value of any type that has a trait is written `any Trait`; a function for all types takes a type parameter, `fn name<T>(x: T)`, and an `enum` lists a few kinds", None),
    word(&["error", "Error", "Exception"], "an error is a type of your own, for example `enum ReadError { Missing }`, listed after `fails`", None),
    word(&["i128", "u128", "int128"], "the widest integers are `i64` and `u64`: `a.checked_add(b)` and `a.checked_mul(b)` give `None` where the result does not fit, `a.mul_full(b)` gives both halves of a product", None),
    word(&["BigInt", "bigint", "BigUint", "BigInteger"], "write `use std.big.{Integer, Natural}`: both hold whole numbers of any size", None),
    word(&["Rc", "Arc", "shared_ptr"], "a value has one owner: the others borrow it, or keep an index into the `Vec` or `std.refs.Slots` that holds it", None),
];

const MEMBERS: &[Word] = &[
    word(&["length", "size", "count"], "", Some("len")),
    word(&["append", "push_back", "add"], "", Some("push")),
    word(&["append", "add", "concat", "extend"], "", Some("push_str")),
    word(&["toString", "to_str", "String", "to_owned"], "", Some("to_string")),
    word(&["includes", "has", "contains_key", "containsKey", "has_key"], "", Some("contains")),
    word(&["toUpperCase", "to_uppercase", "upper", "uppercase", "to_ascii_uppercase", "to_ascii_upper"], "", Some("to_upper")),
    word(&["toLowerCase", "to_lowercase", "lower", "lowercase", "to_ascii_lowercase", "to_ascii_lower"], "", Some("to_lower")),
    word(&["to_uppercase", "upper", "to_ascii_uppercase", "to_upper"], "", Some("to_ascii_upper")),
    word(&["to_lowercase", "lower", "to_ascii_lowercase", "to_lower"], "", Some("to_ascii_lower")),
    word(&["startsWith", "startswith", "hasPrefix"], "", Some("starts_with")),
    word(&["endsWith", "endswith", "hasSuffix"], "", Some("ends_with")),
    word(&["strip"], "", Some("trim")),
    word(&["split_whitespace", "split_ascii_whitespace", "fields"], "", Some("words")),
    word(&["as_bytes"], "", Some("bytes")),
    word(&["splitlines"], "", Some("lines")),
    word(&["unwrap_or"], "the value is taken with a default by `x else { default }`", Some("or")),
    word(&["unwrap_or_else", "getOrElse"], "the value is taken with a default by `x else { default }`", Some("or_else")),
    word(&["unwrap_or_default"], "", Some("or_default")),
    word(&["expect"], "write `x else { panic(\"..\") }`, or handle the missing value", None),
    word(&["ok"], "write `try f()` for a `Result`, or `f() else { .. }` to ignore the error", None),
    word(&["entry", "setdefault"], "write `map.update(key, start) |mut value| { value += 1 }`: it inserts `start` if the key is missing, then changes the value", None),
    word(&["items", "entries"], "", Some("iter")),
    word(&["get_mut"], "", Some("at_mut")),
    word(&["get_mut", "iter_mut", "values_mut"], "change one value with `map.change(key) |mut v| { .. }`, or elements in place with `for mut x in mut xs { .. }` and `xs[i] = value`", None),
    word(&["is_ascii_digit", "is_numeric", "isdigit", "isDigit", "is_digit"], "", Some("is_digit")),
    word(&["is_alphabetic", "is_ascii_alphabetic", "isalpha", "is_letter", "isLetter", "is_alpha"], "", Some("is_ascii_alpha")),
    word(&["is_alphabetic", "is_ascii_alphabetic", "isalpha", "is_letter", "isLetter", "is_ascii_alpha"], "", Some("is_alpha")),
    word(&["is_alphanumeric", "is_ascii_alphanumeric", "isalnum", "is_alnum"], "", Some("is_ascii_alnum")),
    word(&["is_alphanumeric", "is_ascii_alphanumeric", "isalnum", "is_ascii_alnum"], "", Some("is_alnum")),
    word(&["is_whitespace", "is_ascii_whitespace", "isspace", "isWhitespace"], "", Some("is_space")),
    word(&["is_uppercase", "is_ascii_uppercase", "isupper", "is_upper"], "", Some("is_ascii_upper")),
    word(&["is_uppercase", "is_ascii_uppercase", "isupper", "is_ascii_upper"], "", Some("is_upper")),
    word(&["is_lowercase", "is_ascii_lowercase", "islower", "is_lower"], "", Some("is_ascii_lower")),
    word(&["is_lowercase", "is_ascii_lowercase", "islower", "is_ascii_lower"], "", Some("is_lower")),
    word(&["chunks_mut", "chunks_exact_mut", "each_chunk"], "a part is changed through a name for it: `let part = mut xs[at..at + size]`, in a loop over the places where parts begin", None),
    word(&["get", "nth", "charAt"], "", Some("at")),
    word(&["mod_floor", "modulo", "floorMod"], "", Some("rem_floor")),
    word(&["is_infinite", "is_inf", "isinf"], "`x.abs() == f64.INFINITY` asks for an infinite number; `x.is_finite()` is false for it and for NaN", None),
    word(&["to_digit"], "", Some("digit")),
    word(&["into_inner", "into_value"], "", Some("unbox")),
    word(&["substring", "substr", "slice", "subslice"], "a part is written `x[from..to]`", None),
    word(&["charAt", "char_at"], "a byte is `text[i]`, a character `text.chars().nth(i)`", None),
    word(&["reversed"], "backwards: `for x in xs.rev()`; in place: `xs.reverse()`", None),
    word(&["rev"], "only a list or a text can be read backwards, not an iterator: `xs.rev()`, `text.chars_rev()`", None),
    word(&["sorted"], "sort in place: `xs.sort()`, or `xs.sort_by(|a, b| a.cmp(b))`; a sorted copy needs `var copy = xs.clone()` first", None),
    word(&["partial_cmp", "total_cmp", "compare", "compareTo"], "numbers of every kind have a total order, and `cmp` gives an `Ordering`, not an `Option`", Some("cmp")),
    word(&["and_then"], "", Some("map")),
    word(&["forEach", "for_each"], "loop over the items: `for x in xs { .. }`", None),
    word(&["parse"], "text is read with `.to_i64()`, `.to_u32()`, `.to_f64()` and so on, which return an `Option`: `text.to_i64() else { .. }`", None),
    word(&["toInt", "to_integer", "atoi"], "", Some("to_i64")),
    word(&["wrapping_add", "wrapping_sub", "wrapping_mul", "wrapping_neg", "overflowing_add", "overflowing_sub", "overflowing_mul"], "operators that wrap are `a +% b`, `a -% b` and `a *% b`", None),
    word(&["saturating_add", "saturating_sub"], "operators that stop at the ends of the type are `a +| b` and `a -| b`", None),
    word(&["unsigned_abs"], "`x.magnitude()` is the distance to zero as an unsigned number", None),
    word(&["partition_point", "bisect", "bisect_left"], "", Some("lower_bound")),
    word(&["count_chars", "charCount", "rune_count"], "", Some("char_count")),
    word(&["is_ascii_hexdigit", "is_hex", "isxdigit"], "`c.digit(16)` gives the value of a digit, or `None`", None),
    word(&["strftime", "toLocaleString"], "write `use std.calendar.Zone` and `time.format(\"%Y-%m-%d %H:%M\", Zone.local())`", None),
    word(&["toFixed", "toPrecision"], "digits are chosen in a string: `\"{x:.2}\"`", None),
];

const STATICS: &[Word] = &[
    word(&["from", "of"], "a `String` is made with `text.to_string()` or `\"{x}\"`, a list with `[a, b]`, a `Map` or `Set` with `.new()` and `insert`, a number with `x as T`", None),
    word(&["parse", "from_str", "parseInt"], "text is read with `text.to_i64()`, `text.to_u32()`, `text.to_f64()` and so on, which return an `Option`", None),
    word(&["max_value"], "", Some("MAX")),
    word(&["min_value"], "", Some("MIN")),
    word(&["default", "empty", "init"], "", Some("new")),
    word(&["from_iter"], "write `items.collect()`", None),
];

const SERVICES: &[Word] = &[
    word(&["Json.parse", "Json.decode", "Json.loads", "Json.from_str", "Json.read_str"], "text is read with `json.parse(text)?` after `use std.json`, into a type with `@derive(Json)` that is written where the value goes", None),
    word(&["Json.stringify", "Json.encode", "Json.dumps", "Json.to_string"], "every value of a type with `@derive(Json)` has `x.to_json()`", None),
    word(&["In.read_to_end", "In.read_bytes"], "`In.read_all()?` gives the whole input as text; bytes are collected with `while In.read_more(mut bytes)? > 0 {}`", None),
    word(&["In.read_to_string", "In.read_string", "In.read_text", "In.readAll", "In.all"], "", Some("read_all")),
    word(&["In.readline", "In.read_lines", "In.next_line", "In.readLine", "In.get_line"], "all lines: `for line in In.lines() { .. }`; one: `var line: String = \"\"` and `In.read_line(mut line)?`, which is false at the end", None),
    word(&["Out.write", "Out.write_str", "Out.printf", "Out.print_str", "Out.log"], "", Some("print")),
    word(&["Err.write", "Err.write_str", "Err.log"], "", Some("print")),
    word(&["Out.writeln", "Out.write_line", "Out.puts", "Out.line", "Out.printLine"], "", Some("println")),
    word(&["Fs.read_to_string", "Fs.read_file", "Fs.read_string", "Fs.readFile"], "", Some("read_text")),
    word(&["Fs.write_file", "Fs.write_string", "Fs.write_to_file"], "", Some("write_text")),
    word(&["Fs.append"], "", Some("append_text")),
    word(&["Fs.mkdir", "Fs.create_folder"], "", Some("create_dir")),
    word(&["Fs.create_dir_all", "Fs.mkdirs"], "", Some("create_dirs")),
    word(&["Fs.read_dir", "Fs.list_dir", "Fs.listdir", "Fs.readdir"], "", Some("list")),
    word(&["Fs.remove_file", "Fs.delete", "Fs.unlink"], "", Some("remove")),
    word(&["Fs.remove_dir_all"], "", Some("remove_all")),
    word(&["Fs.symlink", "Fs.soft_link"], "write `Fs.create_link(path, target)`: the new name comes first, then what it leads to", None),
    word(&["Fs.hard_link", "Fs.link"], "write `Fs.create_hard_link(path, existing)`: the new name comes first", None),
    word(&["Fs.readlink"], "", Some("read_link")),
    word(&["Fs.chmod", "Fs.set_permissions"], "", Some("set_mode")),
    word(&["Fs.lstat", "Fs.symlink_metadata"], "", Some("link_info")),
    word(&["Fs.stat", "Fs.metadata"], "", Some("info")),
    word(&["Fs.utime", "Fs.touch", "Fs.set_modified"], "write `Fs.set_times(path, accessed, modified)`", None),
    word(&["Env.args", "Env.argv", "Proc.args"], "the arguments are the parameter of `main`: `fn main(args: [str])`; `args[0]` is the program", None),
    word(&["Env.var", "Env.getenv"], "", Some("get")),
    word(&["Proc.quit", "Proc.abort"], "", Some("exit")),
    word(&["Proc.spawn", "Proc.exec", "Proc.command"], "", Some("run")),
    word(&["Clock.sleep"], "", Some("pause")),
    word(&["Rand.int", "Rand.range", "Rand.random_range", "Rand.randint", "Rand.gen_range"], "", Some("between")),
];

const MODULES: &[Word] = &[
    word(&["datetime", "chrono", "date"], "`std.calendar` has time zones, and reads and writes times by a pattern; the service `Clock` tells the time", None),
    word(&["libm"], "`std.special` has erf, gamma and Bessel functions; the other functions are methods: `x.sin()`", None),
    word(&["env"], "arguments are the parameter of `main`: `fn main(args: [str])`; variables: `Env.get(\"HOME\")` in a function that `needs Env`", None),
    word(&["fs", "file"], "files are used through the service `Fs`, which needs no `use`: `Fs.read_text(path)?` in a function that `needs Fs`", None),
    word(&["process"], "use the service `Proc`, which needs no `use`: `Proc.exit(1)`, `Proc.run([..])?` in a function that `needs Proc`", None),
    word(&["stdin", "Read", "BufRead", "Stdin", "Scanner"], "input is read through the service `In`, which needs no `use`: `In.read_all()?` or `In.lines()` in a function that `needs In`", None),
    word(&["stdout", "Write", "BufWriter", "Stdout", "print", "println"], "output is written through the service `Out`, which needs no `use`: `Out.println(..)` in a function that `needs Out`", None),
    word(&["HashMap", "BTreeMap", "Map", "OrderedMap"], "`Map<K, V>` is always in scope and its order is arbitrary but the same in each run; `std.btree.BTree` is sorted by key", None),
    word(&["HashSet", "BTreeSet"], "`Set<T>` is always in scope and its order is arbitrary but the same in each run; `std.btree.SortedSet` is sorted", None),
    word(&["BinaryHeap", "PriorityQueue", "Heap", "heapq"], "write `use std.collections.MinHeap`: the smallest comes out first, and `Reverse(x)` turns the order around", None),
    word(&["VecDeque", "Deque", "Queue", "LinkedList", "deque"], "write `use std.collections.Deque`", None),
    word(&["Vec", "vec", "list", "List"], "`Vec<T>` is always in scope", None),
    word(&["thread", "sync", "async"], "`xs.par_map(f)` uses all cores, and tasks are run by the service `Io`: `dream guide concurrency`", None),
    word(&["str", "strings", "fmt", "math", "cmp", "ops", "convert"], "text, numbers and traits like `Ord` and `Display` need no `use`", None),
    word(&["collections"], "`Vec`, `Map` and `Set` need no `use`; `std.collections` has `Deque`, `MinHeap` and `Bits`", None),
    word(&["random"], "use the service `Rand`: `Rand.below(6)` in a function that `needs Rand`", None),
    word(&["net", "http"], "HTTP is the package `http`: `dream add http`; connections are made through the service `Net`", None),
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
pub fn member(of: &str, name: &str, on_type: bool) -> Option<(&'static str, Option<&'static str>)> {
    if on_type {
        return find(STATICS, name);
    }
    let text = matches!(of, "str" | "String");
    let fits = |w: &Word| match w.instead {
        Some("push") if name == "append" || name == "add" => !text,
        Some("push_str") => of == "String",
        Some("to_ascii_upper" | "to_ascii_lower" | "is_ascii_alpha" | "is_ascii_alnum" | "is_ascii_upper" | "is_ascii_lower") => of == "char",
        Some("is_alpha" | "is_alnum" | "is_upper" | "is_lower") => of != "char",
        Some("to_upper" | "to_lower") => of != "char",
        Some("or" | "map") => of.starts_with("Option"),
        Some("iter") => of.starts_with("Map"),
        Some("at") => of.starts_with("Vec") || of.starts_with('['),
        _ => true,
    };
    MEMBERS.iter().find(|w| w.names.contains(&name) && fits(w)).map(|w| (w.advice, w.instead))
}
pub fn familiar(owner: &str, name: &str) -> Option<String> {
    let word = service(owner, name).or_else(|| member(owner, name, false)).or_else(|| if owner.is_empty() { value(name).or_else(|| ty(name)) } else { None })?;
    let instead = word.1.map(|i| if owner.is_empty() || i.contains('.') { format!("`{i}`") } else { format!("`{owner}.{i}`") });
    Some(match (word.0, instead) {
        ("", instead) => format!("it is {}", instead?),
        (advice, _) => advice.to_string(),
    })
}
pub fn service(service: &str, name: &str) -> Option<(&'static str, Option<&'static str>)> {
    find(SERVICES, &format!("{service}.{name}"))
}
pub fn module(name: &str) -> Option<(&'static str, Option<&'static str>)> {
    find(MODULES, name)
}
