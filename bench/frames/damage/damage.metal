#include <metal_stdlib>
using namespace metal;

struct Shape { float2 at, half_; float radius; uint clip, color, unused; };
struct Seen { float4 position [[position]]; uint shape [[flat]]; };

constant uint GROUND = 0xffffffff;
constant float TILE = 32, ROUND = 12;

vertex Seen piece(device const uint2 *pieces [[buffer(0)]], device const Shape *shapes [[buffer(1)]], device const float4 *clips [[buffer(2)]], constant float2 &scale [[buffer(3)]], uint vertex_ [[vertex_id]], uint instance [[instance_id]]) {
    uint2 p = pieces[instance];
    float2 low = float2(p.y & 0xffff, p.y >> 16) * TILE, high = low + TILE;
    if (p.x != GROUND) {
        device const Shape &s = shapes[p.x];
        float4 k = clips[s.clip];
        low = max(max(low, s.at - s.half_ - 1), k.xy - k.zw - 1);
        high = max(min(min(high, s.at + s.half_ + 1), k.xy + k.zw + 1), low);
    }
    float2 at = select(low, high, bool2(vertex_ & 1, vertex_ & 2));
    return { float4(at.x * scale.x - 1, 1 - at.y * scale.y, 0, 1), p.x };
}

static float inside(float2 p, float2 half_, float radius) {
    float2 q = abs(p) - half_ + radius;
    return saturate(0.5f - length(max(q, 0)) - min(max(q.x, q.y), 0.0f) + radius);
}

fragment float4 colored(Seen seen [[stage_in]], device const Shape *shapes [[buffer(1)]], device const float4 *clips [[buffer(2)]]) {
    if (seen.shape == GROUND) return float4(0.95f, 0.95f, 0.96f, 1);
    device const Shape &s = shapes[seen.shape];
    float4 k = clips[s.clip], color = unpack_unorm4x8_to_float(s.color);
    float2 p = seen.position.xy;
    color.w *= inside(p - s.at, s.half_, s.radius) * inside(p - k.xy, k.zw, ROUND);
    return color;
}
