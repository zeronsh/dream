#!/bin/sh
set -e
from=$1 to=$2 name=$(basename "$1") hand=$(dirname "$0")
mkdir -p "$to"
: > "$to/$name.spv.h"
echo '#define CODE(name) (Code){ name, sizeof name }' > "$to/$name.spv.h"
for f in "$from"/glsl/*.vert "$from"/glsl/*.frag "$from"/glsl/*.comp; do
    [ -f "$f" ] || continue
    own=$(basename "$f" | tr . _)
    glslangValidator -V --target-env vulkan1.3 -I"$from/glsl" -o "$to/$own.spv" "$f" > "$to/$own.txt" || { cat "$to/$own.txt"; exit 1; }
    spirv-opt -O "$to/$own.spv" -o "$to/$own.spv"
    { echo "static const uint32_t $own[] = {"; od -An -v -tx4 "$to/$own.spv" | sed 's/ \([0-9a-f]\{8\}\)/0x\1,/g'; echo "};"; } >> "$to/$name.spv.h"
done
${CC:-cc} -O2 -Wall -I"$to" -I"$hand" -o "$to/$name-c" "$from/$name.c" ${LIBS:--lvulkan -lm}
