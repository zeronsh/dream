(identifier) @variable
(type_identifier) @type
["as" "break" "catch" "comptime" "const" "continue" "defer" "else" "enum" "fail" "fails" "fn" "for" "if" "impl" "in" "is" "let" "loop" "match" "move" "mut" "needs" "provide" "pub" "quote" "return" "service" "struct" "trait" "try" "type" "use" "var" "where" "while" "yield" "macro"] @keyword
["assert" "assume" "ensures" "ghost" "implies" "invariant" "requires" "forall" "exists" "decreases"] @keyword.directive
["false" "true"] @constant.builtin.boolean
["law" "any" "by"] @keyword.directive
["from" "shared" "expect" "test" "linear" "once" "static" "become" "like" "view" "foreign" "union" "out" "when" (assembly)] @keyword
[(string) (string_content) (raw_string)] @string
(character) @constant.character
(escape_sequence) @constant.character.escape
(format) @string.special
(number) @constant.numeric
(label) @label
"@" @attribute
"$" @punctuation.special
[(line_comment) (block_comment)] @comment
["*%=" "+%=" "+|=" "-%=" "-|=" "..=" "<<%" "<<=" ">>%" ">>=" "!=" "%=" "&&" "&=" "*%" "*=" "+%" "+=" "+|" "-%" "-=" "->" "-|" ".." "/=" "<<" "<=" "==" "=>" ">=" ">>" "^=" "|=" "||" "!" "#" "%" "&" "*" "+" "-" "/" "<" "=" ">" "?" "^" "|" "~"] @operator
["://" "," ";" ":" "."] @punctuation.delimiter
["(" ")" "[" "]" "{" "}"] @punctuation.bracket
((type_identifier) @constant (#match? @constant "^[A-Z][A-Z0-9_]+$"))
((type_identifier) @type.builtin (#eq? @type.builtin "Self"))
((identifier) @type.builtin (#any-of? @type.builtin "i8" "i16" "i32" "i64" "isize" "u8" "u16" "u32" "u64" "usize" "f16" "f32" "f64" "bool" "char" "str" "never" "ptr"))
((type_identifier) @constructor (#any-of? @constructor "Some" "None" "Ok" "Err"))
((identifier) @variable.builtin (#eq? @variable.builtin "self"))
(constructed name: (type_identifier) @constructor)
(call function: (identifier) @function)
(character "'" @constant.character)
(needs_clause (type_identifier) @type.effect)
(fails_clause (type_identifier) @type.error)
(path (identifier) @namespace)
(labeled name: (identifier) @variable.other.member)
(quantified name: (identifier) @variable)
(attribute name: (identifier) @attribute)
(macro_name name: (identifier) @function.macro)
(macro_name "!" @function.macro)
(splice "$" @punctuation.special)
(member name: (identifier) @variable.other.member)
(member name: (type_identifier) @type)
(member name: (tuple_index) @variable.other.member)
(method_call name: (identifier) @function.method)
(method_call name: (type_identifier) @constructor)
(function_declaration name: [(identifier) (type_identifier)] @function)
(variable_declaration name: (identifier) @function)
(struct_declaration name: [(identifier) (type_identifier)] @type)
(enum_declaration name: [(identifier) (type_identifier)] @type)
(union_declaration name: (type_identifier) @type)
(type_declaration name: [(identifier) (type_identifier)] @type)
(trait_declaration name: [(identifier) (type_identifier)] @type.interface)
(service_declaration name: [(identifier) (type_identifier)] @type.effect)
(macro_declaration name: [(identifier) (type_identifier)] @function.macro)
(const_declaration name: [(identifier) (type_identifier)] @constant)
(law_declaration name: (identifier) @function)
(any_type "any" @keyword)
(out_parameter name: (identifier) @variable.parameter)
(string "\"" @string)
(byte_string ["\"" "b\""] @string)
(interpolation ["{" "}"] @punctuation.special)
((ensures_clause (identifier) @keyword.directive) (#eq? @keyword.directive "result"))
(enum_declaration body: (block (type_identifier) @constructor))
(function_declaration (parenthesized (labeled name: (identifier) @variable.parameter)))
(source_file ["let" "var"] . (labeled name: (identifier) @variable))
(block ["let" "var"] . (labeled name: (identifier) @variable))
