#include <metal_stdlib>
using namespace metal;

constexpr sampler smooth(filter::linear, address::clamp_to_edge);

static float2 middle(uint2 spot, uint2 size) { return (float2(spot) + 0.5f) / float2(size); }

struct Given { packed_float2 shift; float zoom; };

kernel void lifted(texture2d<half> photo [[texture(0)]], texture2d<half, access::write> to [[texture(2)]], constant Given &given [[buffer(0)]], uint2 spot [[thread_position_in_grid]], uint2 size [[threads_per_grid]]) {
    half3 color = photo.sample(smooth, middle(spot, size) * given.zoom + float2(given.shift), level(0)).xyz;
    to.write(half4(color * color * 4, 1), spot);
}

kernel void halved(texture2d<half> from [[texture(0)]], texture2d<half, access::write> to [[texture(2)]], uint2 spot [[thread_position_in_grid]], uint2 size [[threads_per_grid]]) {
    float2 at = middle(spot, size), by = 1 / float2(from.get_width(), from.get_height());
    half4 corners = from.sample(smooth, at - by, level(0)) + from.sample(smooth, at + float2(by.x, -by.y), level(0)) + from.sample(smooth, at + float2(-by.x, by.y), level(0)) + from.sample(smooth, at + by, level(0));
    to.write((from.sample(smooth, at, level(0)) * 4 + corners) / 8, spot);
}

kernel void joined(texture2d<half> small [[texture(0)]], texture2d<half> own [[texture(1)]], texture2d<half, access::write> to [[texture(2)]], uint2 spot [[thread_position_in_grid]], uint2 size [[threads_per_grid]]) {
    float2 at = middle(spot, size), by = 1 / float2(small.get_width(), small.get_height()), near = by * 0.5f;
    half4 sides = small.sample(smooth, at - float2(by.x, 0), level(0)) + small.sample(smooth, at + float2(by.x, 0), level(0)) + small.sample(smooth, at - float2(0, by.y), level(0)) + small.sample(smooth, at + float2(0, by.y), level(0));
    half4 corners = small.sample(smooth, at - near, level(0)) + small.sample(smooth, at + float2(near.x, -near.y), level(0)) + small.sample(smooth, at + float2(-near.x, near.y), level(0)) + small.sample(smooth, at + near, level(0));
    to.write((sides + corners * 2) / 12 + own.read(spot) * 0.5h, spot);
}

kernel void finished(texture2d<half> full [[texture(0)]], texture2d<half> glow [[texture(1)]], texture2d<half, access::write> to [[texture(2)]], uint2 spot [[thread_position_in_grid]], uint2 size [[threads_per_grid]]) {
    uint2 last = size - 1;
    half3 sides = full.read(uint2(max(spot.x, 1u) - 1, spot.y)).xyz + full.read(uint2(min(spot.x + 1, last.x), spot.y)).xyz + full.read(uint2(spot.x, max(spot.y, 1u) - 1)).xyz + full.read(uint2(spot.x, min(spot.y + 1, last.y))).xyz;
    half3 color = max(full.read(spot).xyz * 1.8h - sides * 0.2h, 0) + glow.sample(smooth, middle(spot, size), level(0)).xyz * 0.25h;
    to.write(half4(sqrt(color / (color + 1)), 1), spot);
}
