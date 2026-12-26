#!/bin/sh
set -e
from=$1 to=$2 name=$(basename "$1") hand=$(dirname "$0")
mkdir -p "$to"
xcrun metal -O2 -std=metal3.0 -o "$to/$name.metallib" "$from/$name.metal"
(cd "$to" && xxd -i "$name.metallib" | sed "s/unsigned char [a-z_]*/static const unsigned char CODE/;/_len/d" > "$name.metallib.h")
clang -O2 -Wall -fobjc-arc -I"$to" -I"$hand" -o "$to/$name-metal" "$from/$name.m" -framework Foundation -framework Metal
[ -f "$to/libmeasure.dylib" ] || clang -O2 -Wall -fobjc-arc -dynamiclib -o "$to/libmeasure.dylib" "$hand/measure-metal.m" -framework Foundation -framework Metal
