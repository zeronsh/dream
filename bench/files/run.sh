#!/bin/bash
set -e
cd "$(dirname "$0")"
out=${OUT:-/tmp/dream-files}
mkdir -p "$out"
${DREAM:-dream} build -O files.dream -o "$out/dream"
${CC:-clang} -O3 -march=native files.c -o "$out/c"
cd "$out"
[ -f data ] || ./c write data 4 2048
TIMEFORMAT="cpu %U %S"
measure() {
    for i in ${ROUNDS:-1 2 3 4 5}; do
        for p in c dream; do echo "$p $* | $({ time "./$p" "$@"; } 2>&1 | tr '\n' ' ')"; done
    done | awk -F'|' '{ split($2, w, " "); if (!($1 in best) || w[1] + 0 > best[$1] + 0) best[$1] = $2 } END { for (k in best) print k best[k] }' | sort
    for p in c dream; do
        strace -f --seccomp-bpf -c -e 'trace=!clock_gettime' -o calls "./$p" "$@" > /dev/null
        echo "$p $* system calls $(awk '$NF == "total" { print $(NF-1) == "" ? $3 : $4 }' calls)"
    done
}
for depth in 1 32 128; do measure reads data $depth $((depth * 1000 + 3000)); done
for clients in 1 8 64 512; do measure commits log $clients $((clients * 400)); done
measure write other 4 512
measure read other 4 512
for i in ${ROUNDS:-1 2 3}; do
    for p in c dream; do
        ./$p serve data 32 7171 > beside &
        echo "$p answers $(./c ping x 7171 30000) $(wait; cat beside)"
    done
done | sort
