#version 450
#extension GL_EXT_samplerless_texture_functions : require
struct Quad { vec2 at; vec2 size; vec4 from; vec4 fill; vec4 edge_color; float round; float edge; float soft; float kind; };
layout(std430, binding = 0) readonly buffer Quads { Quad all[]; };
layout(binding = 8) uniform texture2D letters;
layout(binding = 9) uniform texture2D pictures;
layout(binding = 17) uniform sampler smooth_;
layout(location = 0) in vec2 inside;
layout(location = 1) in vec2 where;
layout(location = 2) flat in uint i;
layout(location = 0) out vec4 color;
void main() {
    Quad q = all[i];
    if (q.kind == 1.0) {
        color = q.fill * texelFetch(letters, ivec2(where), 0).r;
        return;
    }
    if (q.kind == 2.0) {
        color = textureLod(sampler2D(pictures, smooth_), where / vec2(textureSize(pictures, 0)), 0.0) * q.fill.a;
        return;
    }
    vec2 half_size = q.size / 2.0;
    float round = min(q.round, min(half_size.x, half_size.y));
    vec2 d = abs(inside) - half_size + round;
    float away = length(max(d, 0.0)) + min(max(d.x, d.y), 0.0) - round;
    if (q.soft > 0.0) {
        color = q.fill * (1.0 - smoothstep(-q.soft, q.soft, away));
        return;
    }
    float cover = clamp(0.5 - away, 0.0, 1.0);
    float inner = q.edge > 0.0 ? clamp(0.5 - away - q.edge, 0.0, 1.0) : 1.0;
    color = mix(q.edge_color, q.fill, inner) * cover;
}
