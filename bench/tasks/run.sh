#!/bin/sh
set -e
cd "$(dirname "$0")"
out=${OUT:-/tmp/dream-tasks}
mkdir -p "$out"
${DREAM:-dream} build -O tasks.dream -o "$out/dream"
${CC:-clang} -O3 -march=native -pthread tasks.c -o "$out/c"
rustc --edition 2024 -O -Ctarget-cpu=native tasks.rs -o "$out/rust"
for p in dream c rust; do
    for i in 1 2 3 4 5; do "$out/$p"; done | awk -v p=$p '{ n = $(NF-1); $(NF-1) = $NF = ""; if (!($0 in m)) { m[$0] = n; o[++k] = $0 } if (n < m[$0]) m[$0] = n } END { for (i = 1; i <= k; i++) printf "%-6s %-32s %8.1f ns\n", p, o[i], m[o[i]] }'
done
