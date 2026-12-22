#!/bin/sh
set -e
here=$(cd "$(dirname "$0")" && pwd)
grammar=$(dirname "$here")/tree-sitter
config=${XDG_CONFIG_HOME:-$HOME/.config}/helix
mkdir -p "$config/runtime/queries" "$config/runtime/grammars"
rm -rf "$config/runtime/queries/dream"
cp -R "$here/queries/dream" "$config/runtime/queries/dream"
if ! grep -qs '^name = "dream"' "$config/languages.toml"; then
  { [ ! -s "$config/languages.toml" ] || echo; sed "s|TREE_SITTER_FOLDER|$grammar|" "$here/languages.toml"; } >> "$config/languages.toml"
fi
"${CC:-cc}" -shared -fPIC -O2 -I "$grammar/src" -o "$config/runtime/grammars/dream.so" "$grammar/src/parser.c"
echo "Helix knows Dream now; \`hx --health dream\` shows what it found"
