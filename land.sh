#!/bin/sh
cd "$(git rev-parse --show-toplevel)" || exit 1
if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
    echo "not landed: commit your changes first" >&2
    exit 1
fi
seen=$(git rev-parse --git-path checked-by-land)
for turn in 1 2 3 4 5 6; do
    git fetch -q origin main || exit 1
    git rebase -q origin/main || { echo "not landed: the rebase stopped" >&2; exit 1; }
    state=$(git rev-parse HEAD:crates HEAD:Cargo.toml HEAD:Cargo.lock)
    if [ "$state" != "$(cat "$seen" 2>/dev/null)" ]; then
        cargo check -q --workspace --all-targets || { echo "not landed: a crate, a test or an example does not compile" >&2; exit 1; }
        printf '%s\n' "$state" > "$seen"
    fi
    for file in $(git diff --name-only --diff-filter=AM origin/main...HEAD); do
        case $(head -c 4 "$file" | od -An -tx1 | tr -d ' ') in
            7f454c46 | cffaedfe | 0061736d | 4d5a*) echo "not landed: $file is a built program" >&2; exit 1 ;;
        esac
    done
    changed=$(git diff --name-only --diff-filter=AM origin/main...HEAD -- 'std/*.dream')
    if [ -n "$changed" ]; then
        cargo build -q -p dream || exit 1
        for file in $changed; do
            "${CARGO_TARGET_DIR:-target}/debug/dream" check "$file" || { echo "not landed: $file" >&2; exit 1; }
        done
    fi
    if git push -q origin HEAD:main 2>/dev/null; then
        echo "landed $(git log --oneline -1)"
        exit 0
    fi
done
echo "not landed: main moved six times" >&2
exit 1
