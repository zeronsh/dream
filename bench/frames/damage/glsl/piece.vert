#version 460
#extension GL_GOOGLE_include_directive : require
#include "shared.glsl"
layout(std430, binding = 0) readonly buffer Pieces { uvec2 pieces[]; };
layout(std430, binding = 1) readonly buffer Shapes { Shape shapes[]; };
layout(std430, binding = 2) readonly buffer Clips { vec4 clips[]; };
layout(push_constant) uniform Given { vec2 scale; };
layout(location = 0) out flat uint seen;

void main() {
    uvec2 p = pieces[gl_InstanceIndex];
    vec2 low = vec2(p.y & 0xffff, p.y >> 16) * TILE, high = low + TILE;
    if (p.x != GROUND) {
        Shape s = shapes[p.x];
        vec4 k = clips[s.clip];
        low = max(max(low, s.at - s.half_ - 1), k.xy - k.zw - 1);
        high = max(min(min(high, s.at + s.half_ + 1), k.xy + k.zw + 1), low);
    }
    vec2 at = vec2((gl_VertexIndex & 1) == 0 ? low.x : high.x, (gl_VertexIndex & 2) == 0 ? low.y : high.y);
    seen = p.x;
    gl_Position = vec4(at.x * scale.x - 1, 1 - at.y * scale.y, 0, 1);
}
