local M = {}

local here = vim.fs.dirname(vim.fs.dirname(debug.getinfo(1, "S").source:sub(2)))
local source = vim.fs.joinpath(vim.fs.dirname(here), "tree-sitter", "src")
local folder = vim.fs.joinpath(vim.fn.stdpath("data"), "dream")

local function newer(a, b)
  local x, y = vim.uv.fs_stat(a), vim.uv.fs_stat(b)
  return y == nil or (x ~= nil and x.mtime.sec > y.mtime.sec)
end

local parser = vim.fs.joinpath(folder, "dream.so")

function M.build(done)
  local compiler = vim.env.CC or vim.iter({ "cc", "clang", "gcc" }):find(function(c) return vim.fn.executable(c) == 1 end)
  if not compiler then return done(false, "the parser of Dream needs a C compiler to be built") end
  vim.fn.mkdir(folder, "p")
  local new = parser .. "." .. vim.fn.getpid()
  local command = { compiler, "-shared", "-fPIC", "-O2", "-I", source, "-o", new, vim.fs.joinpath(source, "parser.c") }
  vim.system(command, { text = true }, function(result)
    local ok = result.code == 0 and vim.uv.fs_rename(new, parser)
    vim.schedule(function() done(ok, result.stderr) end)
  end)
end

local function start(buffer)
  if not vim.api.nvim_buf_is_loaded(buffer) then return end
  if pcall(vim.treesitter.language.add, "dream", { path = parser }) then
    vim.treesitter.start(buffer, "dream")
  end
end

function M.color(buffer)
  local source_file = vim.fs.joinpath(source, "parser.c")
  if vim.uv.fs_stat(source_file) == nil or not newer(source_file, parser) then return start(buffer) end
  M.build(function(ok, problem)
    if ok then start(buffer) else vim.notify(problem, vim.log.levels.WARN) end
  end)
end

return M
