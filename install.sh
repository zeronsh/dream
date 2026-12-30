#!/bin/sh
set -eu

repository=https://github.com/zeronsh/dream
home=${DREAM_HOME:-$HOME/.dream}
version=${DREAM_VERSION:-latest}

stop() {
    echo "dream: $1" >&2
    exit 1
}

case $(uname -s)-$(uname -m) in
    Linux-x86_64 | Linux-amd64) machine=x86_64-linux ;;
    Linux-aarch64 | Linux-arm64) machine=aarch64-linux ;;
    Darwin-arm64) machine=aarch64-macos ;;
    Darwin-x86_64)
        [ "$(sysctl -n hw.optional.arm64 2>/dev/null || echo 0)" = 1 ] || stop "Macs with an Intel processor are not supported"
        machine=aarch64-macos
        ;;
    *) stop "there is no build for $(uname -s) on $(uname -m)" ;;
esac

if [ "$machine" = x86_64-linux ] && ! grep -qw avx2 /proc/cpuinfo 2>/dev/null; then
    echo "dream: this processor has no AVX2; programs built with -O need --cpu to run here" >&2
fi

case $version in
    latest) from=$repository/releases/latest/download ;;
    *) from=$repository/releases/download/$version ;;
esac
from=${DREAM_FROM:-$from}

fetch() {
    if command -v curl >/dev/null; then
        curl -fsSL "$1" -o "$2"
    elif command -v wget >/dev/null; then
        wget -qO "$2" "$1"
    else
        stop "curl or wget is needed"
    fi
}

sum() {
    if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1
}

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
archive=dream-$machine.tar.gz
echo "fetching $archive"
fetch "$from/$archive" "$work/$archive" || stop "cannot fetch $from/$archive"
fetch "$from/SHA256SUMS" "$work/SHA256SUMS" || stop "cannot fetch $from/SHA256SUMS"
wanted=$(sed -n "s/^\([0-9a-f]\{64\}\)  $archive\$/\1/p" "$work/SHA256SUMS")
[ -n "$wanted" ] || stop "SHA256SUMS does not name $archive"
[ "$(sum "$work/$archive")" = "$wanted" ] || stop "$archive is damaged: its checksum is wrong"

tar -xzf "$work/$archive" -C "$work"
"$work/dream" --version >/dev/null || stop "the compiler does not run on this machine"
mkdir -p "$home/bin"
rm -f "$home/bin/dream.std" "$home/bin/dream.std32" "$home/bin/dream.fmt" "$home/bin"/dream.std.[0-9]* "$home/bin"/dream.std32.[0-9]* "$home/bin"/dream.fmt.[0-9]*
mv "$work/dream" "$home/bin/dream.new"
mv "$home/bin/dream.new" "$home/bin/dream"
"$home/bin/dream" make-std </dev/null >/dev/null 2>&1 || true
echo "installed $("$home/bin/dream" --version) in $home/bin"

case :$PATH: in
    *":$home/bin:"*) ;;
    *)
        case ${SHELL:-} in
            */zsh) file=${ZDOTDIR:-$HOME}/.zshrc ;;
            */bash) [ "$(uname -s)" = Darwin ] && file=$HOME/.bash_profile || file=$HOME/.bashrc ;;
            */fish) file=${XDG_CONFIG_HOME:-$HOME/.config}/fish/conf.d/dream.fish ;;
            *) file=$HOME/.profile ;;
        esac
        case $file in
            *.fish) line="fish_add_path \"$home/bin\"" ;;
            *) line="export PATH=\"$home/bin:\$PATH\"" ;;
        esac
        if [ -z "${DREAM_KEEP_PATH:-}" ]; then
            mkdir -p "$(dirname "$file")"
            grep -qsF "$line" "$file" || printf '\n%s\n' "$line" >> "$file"
            echo "added $home/bin to PATH in $file; open a new terminal, or run:"
        else
            echo "add it to PATH:"
        fi
        echo "  $line"
        ;;
esac
echo "start with: dream new hello && cd hello && dream run"
