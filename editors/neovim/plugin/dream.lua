if vim.g.loaded_dream or vim.fn.has("nvim-0.11") == 0 then return end
vim.g.loaded_dream = true

vim.filetype.add({ extension = { dream = "dream" } })
vim.lsp.enable("dream")

local links = {
  ["@lsp.type.contract.dream"] = "@keyword.directive",
  ["@lsp.type.effect.dream"] = "@type.effect",
  ["@lsp.type.error.dream"] = "@type.error",
  ["@lsp.type.label.dream"] = "@label",
}
local function link()
  for name, target in pairs(links) do vim.api.nvim_set_hl(0, name, { link = target, default = true }) end
  vim.api.nvim_set_hl(0, "@lsp.mod.mutable.dream", { underline = true, default = true })
end
link()
vim.api.nvim_create_autocmd("ColorScheme", { group = vim.api.nvim_create_augroup("dream_colors", {}), callback = link })

vim.api.nvim_create_user_command("DreamBuildParser", function()
  require("dream").build(function(ok, problem)
    vim.notify(ok and "the parser of Dream is built" or problem, ok and vim.log.levels.INFO or vim.log.levels.ERROR)
  end)
end, { desc = "Build the tree-sitter parser of Dream" })
