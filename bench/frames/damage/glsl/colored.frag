#version 460
#extension GL_GOOGLE_include_directive : require
#include "shared.glsl"
layout(std430, binding = 1) readonly buffer Shapes { Shape shapes[]; };
layout(std430, binding = 2) readonly buffer Clips { vec4 clips[]; };
layout(location = 0) in flat uint seen;
layout(location = 0) out vec4 shown;

float inside(vec2 p, vec2 half_, float radius) {
    vec2 q = abs(p) - half_ + radius;
    float away = length(max(q, 0)) + min(max(q.x, q.y), 0) - radius;
    return clamp(0.5 - away, 0, 1);
}

void main() {
    if (seen == GROUND) { shown = vec4(0.95, 0.95, 0.96, 1); return; }
    Shape s = shapes[seen];
    vec4 k = clips[s.clip];
    vec2 p = gl_FragCoord.xy;
    vec4 color = unpackUnorm4x8(s.color);
    shown = vec4(color.xyz, color.w * inside(p - s.at, s.half_, s.radius) * inside(p - k.xy, k.zw, ROUND));
}
