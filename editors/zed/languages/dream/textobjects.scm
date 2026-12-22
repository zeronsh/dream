(function_declaration body: (block "{" (_)* @function.inside "}")) @function.around
(law_declaration body: (block "{" (_)* @function.inside "}")) @function.around
(test_declaration body: (block "{" (_)* @function.inside "}")) @function.around
(struct_declaration body: (block "{" (_)* @class.inside "}")) @class.around
(enum_declaration body: (block "{" (_)* @class.inside "}")) @class.around
(trait_declaration body: (block "{" (_)* @class.inside "}")) @class.around
(service_declaration body: (block "{" (_)* @class.inside "}")) @class.around
(impl_block body: (block "{" (_)* @class.inside "}")) @class.around
(line_comment)+ @comment.around
