#include <metal_stdlib>
using namespace metal;

struct Object { packed_float3 at; float size; packed_float3 speed; uint color; };
struct Mesh { uint count; atomic_uint copies; uint first; int base; uint first_copy; };
struct Moved { float4 right, up, ahead, sides, sun_right, sun_up; float step, far, shade; uint count; };
struct Drawn { float4 right, up, ahead, lens, sun_right, sun_up, sun_ahead; };
struct Light { packed_float3 sun; float texel; };
struct Seen { float4 position [[position]]; half3 normal, color; float3 shade; };

constant float3 BOX = float3(120, 20, 120);
constexpr sampler shading(filter::linear, address::clamp_to_edge, compare_func::less_equal);

static float over(float4 row, float3 p) { return dot(row, float4(p, 1)); }

kernel void step_(device Object *objects [[buffer(0)]], device Mesh *near [[buffer(1)]], device Mesh *dark [[buffer(2)]], device uint *seen [[buffer(3)]], device uint *cast [[buffer(4)]], constant Moved &g [[buffer(5)]], uint i [[thread_position_in_grid]]) {
    Object o = objects[i];
    float3 speed = o.speed, p = float3(o.at) + speed * g.step;
    speed = select(speed, -speed, abs(p) > BOX);
    p = clamp(p, -BOX, BOX);
    o.at = p, o.speed = speed;
    objects[i] = o;
    float x = abs(over(g.right, p)), y = abs(over(g.up, p)), z = over(g.ahead, p);
    if (z > -o.size && z < g.far && x * g.sides.x - z * g.sides.y < o.size && y * g.sides.z - z * g.sides.w < o.size) {
        float part = o.size / max(z, 0.5f);
        uint mesh = part > 0.06f ? 0 : part > 0.02f ? 1 : part > 0.008f ? 2 : 3;
        seen[mesh * g.count + atomic_fetch_add_explicit(&near[mesh].copies, 1, memory_order_relaxed)] = i;
    }
    float edge = 1 + o.size * g.shade;
    if (abs(over(g.sun_right, p)) < edge && abs(over(g.sun_up, p)) < edge) {
        uint mesh = o.size > 0.6f ? 0 : 1;
        cast[mesh * g.count + atomic_fetch_add_explicit(&dark[mesh].copies, 1, memory_order_relaxed)] = i;
    }
}

static float3 shaded(constant Drawn &g, float3 p) { return float3(over(g.sun_right, p), over(g.sun_up, p), over(g.sun_ahead, p)); }

static float4 seen_by(constant Drawn &g, float3 p) {
    float z = over(g.ahead, p);
    return float4(over(g.right, p) * g.lens.x, over(g.up, p) * g.lens.y, z * g.lens.z + g.lens.w, z);
}

vertex float4 cast(device const float4 *corners [[buffer(0)]], device const uint *cast [[buffer(1)]], device const Object *objects [[buffer(2)]], constant Drawn &g [[buffer(3)]], uint corner [[vertex_id]], uint copy [[instance_id]]) {
    device const Object &o = objects[cast[copy]];
    return float4(shaded(g, float3(o.at) + corners[corner].xyz * o.size), 1);
}

vertex Seen ball(device const float4 *corners [[buffer(0)]], device const uint *seen [[buffer(1)]], device const Object *objects [[buffer(2)]], constant Drawn &g [[buffer(3)]], uint corner [[vertex_id]], uint copy [[instance_id]]) {
    device const Object &o = objects[seen[copy]];
    float3 normal = corners[corner].xyz, p = float3(o.at) + normal * o.size;
    return { seen_by(g, p), half3(normal), half3(unpack_unorm4x8_to_half(o.color).xyz), shaded(g, p) };
}

vertex Seen ground(constant Drawn &g [[buffer(3)]], uint corner [[vertex_id]]) {
    float3 p = float3(corner & 1 ? 150 : -150, -21, corner & 2 ? -150 : 150);
    return { seen_by(g, p), half3(0, 1, 0), half3(0.5h), shaded(g, p) };
}

fragment half4 lit(Seen seen [[stage_in]], depth2d<float> shades [[texture(0)]], constant Light &g [[buffer(0)]]) {
    float2 at = float2(seen.shade.x * 0.5f + 0.5f, 0.5f - seen.shade.y * 0.5f);
    half light = 1;
    if (all(at > 0) && all(at < 1)) {
        light = 0;
        for (int y = -1; y < 2; y++)
            for (int x = -1; x < 2; x++) light += half(shades.sample_compare(shading, at + float2(x, y) * g.texel, seen.shade.z - 0.002f, level(0)));
        light /= 9;
    }
    return half4(seen.color * (0.25h + 0.75h * light * max(-dot(normalize(seen.normal), half3(g.sun)), 0.0h)), 1);
}
