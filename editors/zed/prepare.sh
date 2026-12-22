#!/bin/sh
set -e
here=$(cd "$(dirname "$0")" && pwd)
top=$(git -C "$here" rev-parse --show-toplevel)
store=$(git -C "$here" rev-parse --path-format=absolute --git-common-dir)
git -C "$top" diff --quiet HEAD -- editors/tree-sitter/src || { echo "commit the changes in editors/tree-sitter first: Zed reads the grammar from git" >&2; exit 1; }
rev=$(git -C "$top" log -1 --format=%H)
out=${1:-$top/target/zed-dream}
rm -rf "$out/languages" "$out/src" "$out/grammars" "$out/extension.wasm"
mkdir -p "$out"
cp -R "$here/languages" "$here/src" "$here/Cargo.toml" "$out"
{
  cat "$here/extension.toml"
  printf '\n[grammars.dream]\nrepository = "file://%s"\nrev = "%s"\npath = "editors/tree-sitter"\n' "$store" "$rev"
} > "$out/extension.toml"
echo "in Zed run \`zed: install dev extension\` and choose $out"
