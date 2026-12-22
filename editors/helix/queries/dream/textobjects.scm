(function_declaration body: (_) @function.inside) @function.around
(law_declaration body: (_) @function.inside) @function.around
(test_declaration body: (_) @test.inside) @test.around
(struct_declaration body: (_) @class.inside) @class.around
(enum_declaration body: (_) @class.inside) @class.around
(trait_declaration body: (_) @class.inside) @class.around
(service_declaration body: (_) @class.inside) @class.around
(impl_block body: (_) @class.inside) @class.around
[(line_comment) (block_comment)] @comment.inside
(line_comment)+ @comment.around
