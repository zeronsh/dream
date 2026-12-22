local buffer = vim.api.nvim_get_current_buf()

vim.bo.commentstring = "// %s"
vim.bo.comments = "s1:/*,mb:*,ex:*/,://"
vim.bo.expandtab = true
vim.bo.shiftwidth = 4
vim.bo.softtabstop = 4
vim.bo.smartindent = true

require("dream").color(buffer)

vim.api.nvim_create_autocmd("BufWritePre", {
  buffer = buffer,
  group = vim.api.nvim_create_augroup("dream_format_" .. buffer, {}),
  callback = function()
    if vim.g.dream_format_on_save == false then return end
    if #vim.lsp.get_clients({ bufnr = buffer, name = "dream", method = "textDocument/formatting" }) > 0 then
      vim.lsp.buf.format({ bufnr = buffer, name = "dream", timeout_ms = 2000 })
    end
  end,
})
