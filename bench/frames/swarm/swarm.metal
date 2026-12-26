#include <metal_stdlib>
using namespace metal;

constant uint SIDE = 512, WIDE = 256;

struct Given { uint count; float step; };
struct View { float2 scale, size; };
struct Spark { float4 position [[position]]; float2 at; half3 color [[flat]]; };

static uint cell_of(float at) { return min(uint(at), SIDE - 1); }

kernel void zeroed(device uint4 *counts [[buffer(0)]], uint i [[thread_position_in_grid]]) { counts[i] = 0; }

kernel void seated(device const float4 *particles [[buffer(0)]], device uint2 *seats [[buffer(1)]], device atomic_uint *counts [[buffer(2)]], uint i [[thread_position_in_grid]]) {
    float2 p = particles[i].xy;
    uint cell = cell_of(p.y) * SIDE + cell_of(p.x);
    seats[i] = uint2(cell, atomic_fetch_add_explicit(&counts[cell], 1, memory_order_relaxed));
}

static uint before_of(uint own, threadgroup uint *parts, uint group, uint lane) {
    uint inside = simd_prefix_exclusive_sum(own), sum = simd_sum(own);
    if (lane == 0) parts[group] = sum;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    return inside + simd_sum(lane < group ? parts[lane] : 0);
}

kernel void summed(device const uint4 *counts [[buffer(0)]], device uint *sums [[buffer(1)]], threadgroup uint *parts [[threadgroup(0)]], uint group [[threadgroup_position_in_grid]], uint i [[thread_position_in_grid]], uint own [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]], uint all [[simdgroups_per_threadgroup]]) {
    uint4 c = counts[i];
    uint sum = simd_sum(c.x + c.y + c.z + c.w);
    if (lane == 0) parts[own] = sum;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if (own != 0) return;
    sum = simd_sum(lane < all ? parts[lane] : 0);
    if (lane == 0) sums[group] = sum;
}

kernel void added(device const uint *sums [[buffer(0)]], device uint *before [[buffer(1)]], threadgroup uint *parts [[threadgroup(0)]], uint own [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]], uint wide [[threads_per_simdgroup]]) {
    uint i = own * wide + lane;
    before[i] = before_of(sums[i], parts, own, lane);
}

kernel void spread(device const uint4 *counts [[buffer(0)]], device const uint *before [[buffer(1)]], device uint4 *starts [[buffer(2)]], threadgroup uint *parts [[threadgroup(0)]], uint group [[threadgroup_position_in_grid]], uint own [[simdgroup_index_in_threadgroup]], uint lane [[thread_index_in_simdgroup]], uint wide [[threads_per_simdgroup]]) {
    uint i = group * WIDE + own * wide + lane;
    uint4 c = counts[i];
    uint sum = before[group] + before_of(c.x + c.y + c.z + c.w, parts, own, lane);
    starts[i] = uint4(sum, sum + c.x, sum + c.x + c.y, sum + c.x + c.y + c.z);
}

kernel void sorted(device const float4 *particles [[buffer(0)]], device const uint2 *seats [[buffer(1)]], device const uint *starts [[buffer(2)]], device float4 *to [[buffer(3)]], uint i [[thread_position_in_grid]]) {
    uint2 seat = seats[i];
    to[starts[seat.x] + seat.y] = particles[i];
}

kernel void pushed(device const float4 *others [[buffer(0)]], device const uint *counts [[buffer(1)]], device const uint *starts [[buffer(2)]], device float4 *moved [[buffer(3)]], constant Given &g [[buffer(4)]], uint i [[thread_position_in_grid]]) {
    float4 me = others[i];
    uint x = cell_of(me.x), y = cell_of(me.y);
    float2 force = 0;
    for (uint row = max(y, 1u) - 1; row < min(y + 2, SIDE); row++) {
        uint first = row * SIDE + max(x, 1u) - 1, last = row * SIDE + min(x + 1, SIDE - 1);
        uint end = starts[last] + counts[last];
        for (uint k = starts[first]; k < end; k++) {
            float4 other = others[k];
            float2 away = me.xy - other.xy;
            float square = dot(away, away);
            if (square < 1 && square > 0) {
                float back = rsqrt(square), near = 1 - square * back;
                force += away * (60 * near * back) + (other.zw - me.zw) * (2 * near);
            }
        }
    }
    float2 middle = me.xy - float2(SIDE / 2);
    force += float2(-middle.y, middle.x) * 0.06f - middle * 0.03f;
    float2 speed = me.zw + force * g.step, at = me.xy + speed * g.step;
    speed = select(speed, -speed * 0.5f, at < 0 || at > float(SIDE));
    moved[i] = float4(clamp(at, 0, float(SIDE)), speed);
}

vertex Spark spark(device const float4 *particles [[buffer(0)]], constant View &g [[buffer(1)]], uint i [[vertex_id]]) {
    const float2 corners[3] = { float2(-1.732f, -1), float2(1.732f, -1), float2(0, 2) };
    float4 p = particles[i / 3];
    float2 at = corners[i % 3];
    float fast = min(dot(p.zw, p.zw) / 100, 1.0f);
    return { float4((p.xy * (2.0f / 512) - 1) * g.scale + at * g.size, 0, 1), at, half3(0.1f + 0.6f * fast, 0.2f + 0.2f * fast, 0.5f - 0.3f * fast) };
}

fragment half4 glow(Spark spark [[stage_in]]) { return half4(spark.color * half(max(1 - dot(spark.at, spark.at), 0.0f)), 1); }
