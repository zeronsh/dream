(attribute) @annotation
(function_declaration "fn" @context name: (_) @name) @item
(struct_declaration "struct" @context name: (_) @name) @item
(enum_declaration "enum" @context name: (_) @name) @item
(trait_declaration "trait" @context name: (_) @name) @item
(service_declaration "service" @context name: (_) @name) @item
(macro_declaration "macro" @context name: (_) @name) @item
(law_declaration "law" @context name: (_) @name) @item
(test_declaration "test" @context name: (_) @name) @item
(impl_block "impl" @context . (type_parameters)? . [(type_identifier) (identifier) (parenthesized) (bracketed)] @name ("for" @context . [(type_identifier) (identifier) (parenthesized) (bracketed)] @name)?) @item
(source_file (type_declaration "type" @context name: (_) @name) @item)
(source_file (const_declaration "const" @context name: (_) @name) @item)
