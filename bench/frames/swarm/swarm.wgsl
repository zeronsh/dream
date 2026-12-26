const SIDE = 512u;

struct Moved { count: u32, step: f32 }
struct Shown { scale: vec2f, size: vec2f }

fn cell_of(at: f32) -> u32 { return min(u32(at), SIDE - 1); }

@group(0) @binding(0) var<storage, read> seated_from: array<vec4f>;
@group(0) @binding(1) var<storage, read_write> seated_seats: array<vec2u>;
@group(0) @binding(2) var<storage, read_write> seated_counts: array<atomic<u32>>;
var<immediate> given: Moved;

@compute @workgroup_size(64)
fn seated(@builtin(global_invocation_id) id: vec3u) {
    let i = id.x;
    if i >= given.count { return; }
    let p = seated_from[i];
    let cell = cell_of(p.y) * SIDE + cell_of(p.x);
    seated_seats[i] = vec2u(cell, atomicAdd(&seated_counts[cell], 1));
}

var<workgroup> parts: array<u32, 256>;

@group(0) @binding(0) var<storage, read> summed_counts: array<vec4u>;
@group(0) @binding(1) var<storage, read_write> summed_sums: array<u32>;

@compute @workgroup_size(256)
fn summed(@builtin(local_invocation_index) lane: u32, @builtin(global_invocation_id) id: vec3u, @builtin(workgroup_id) group: vec3u) {
    let c = summed_counts[id.x];
    parts[lane] = c.x + c.y + c.z + c.w;
    for (var width = 128u; width > 0; width >>= 1) {
        workgroupBarrier();
        if lane < width { parts[lane] += parts[lane + width]; }
    }
    if lane == 0 { summed_sums[group.x] = parts[0]; }
}

fn before_of(lane: u32, own: u32) -> u32 {
    parts[lane] = own;
    for (var width = 1u; width < 256; width <<= 1) {
        workgroupBarrier();
        if (lane & width) != 0 { parts[lane] += parts[(lane & ~(width - 1)) - 1]; }
    }
    return parts[lane] - own;
}

@group(0) @binding(0) var<storage, read> added_sums: array<u32>;
@group(0) @binding(1) var<storage, read_write> added_before: array<u32>;

@compute @workgroup_size(256)
fn added(@builtin(local_invocation_index) lane: u32) {
    added_before[lane] = before_of(lane, added_sums[lane]);
}

@group(0) @binding(0) var<storage, read> spread_counts: array<vec4u>;
@group(0) @binding(1) var<storage, read> spread_before: array<u32>;
@group(0) @binding(2) var<storage, read_write> spread_starts: array<vec4u>;

@compute @workgroup_size(256)
fn spread(@builtin(local_invocation_index) lane: u32, @builtin(global_invocation_id) id: vec3u, @builtin(workgroup_id) group: vec3u) {
    let c = spread_counts[id.x];
    let sum = spread_before[group.x] + before_of(lane, c.x + c.y + c.z + c.w);
    spread_starts[id.x] = vec4u(sum, sum + c.x, sum + c.x + c.y, sum + c.x + c.y + c.z);
}

@group(0) @binding(0) var<storage, read> sorted_from: array<vec4f>;
@group(0) @binding(1) var<storage, read> sorted_seats: array<vec2u>;
@group(0) @binding(2) var<storage, read> sorted_starts: array<u32>;
@group(0) @binding(3) var<storage, read_write> sorted_out: array<vec4f>;

@compute @workgroup_size(64)
fn sorted(@builtin(global_invocation_id) id: vec3u) {
    let i = id.x;
    if i >= given.count { return; }
    let seat = sorted_seats[i];
    sorted_out[sorted_starts[seat.x] + seat.y] = sorted_from[i];
}

@group(0) @binding(0) var<storage, read> others: array<vec4f>;
@group(0) @binding(1) var<storage, read> counts: array<u32>;
@group(0) @binding(2) var<storage, read> starts: array<u32>;
@group(0) @binding(3) var<storage, read_write> moved: array<vec4f>;

@compute @workgroup_size(64)
fn pushed(@builtin(global_invocation_id) id: vec3u) {
    let i = id.x;
    if i >= given.count { return; }
    let me = others[i];
    let x = cell_of(me.x);
    let y = cell_of(me.y);
    var force = vec2f(0);
    for (var row = max(y, 1) - 1; row < min(y + 2, SIDE); row++) {
        let first = row * SIDE + max(x, 1) - 1;
        let last = row * SIDE + min(x + 1, SIDE - 1);
        let end = starts[last] + counts[last];
        for (var k = starts[first]; k < end; k++) {
            let other = others[k];
            let away = me.xy - other.xy;
            let square = dot(away, away);
            if square < 1 && square > 0 {
                let far = sqrt(square);
                let near = 1 - far;
                force += away * (60 * near / far) + (other.zw - me.zw) * (2 * near);
            }
        }
    }
    let middle = me.xy - f32(SIDE / 2);
    force += vec2f(-middle.y, middle.x) * 0.06 - middle * 0.03;
    var speed = me.zw + force * given.step;
    let at = me.xy + speed * given.step;
    speed = select(speed, -speed * 0.5, (at < vec2f(0)) | (at > vec2f(f32(SIDE))));
    moved[i] = vec4f(clamp(at, vec2f(0), vec2f(f32(SIDE))), speed);
}

struct Spark { @builtin(position) place: vec4f, @location(0) at: vec2f, @location(1) color: vec3f }

@group(0) @binding(0) var<storage, read> particles: array<vec4f>;
var<immediate> view: Shown;

@vertex
fn spark(@builtin(vertex_index) vertex: u32) -> Spark {
    var corners = array(vec2f(-1.732, -1), vec2f(1.732, -1), vec2f(0, 2));
    let p = particles[vertex / 3];
    let at = corners[vertex % 3];
    let fast = min(dot(p.zw, p.zw) / 100, 1);
    let place = (p.xy * (2.0 / 512) - 1) * view.scale + at * view.size;
    return Spark(vec4f(place, 0, 1), at, vec3f(0.1 + 0.6 * fast, 0.2 + 0.2 * fast, 0.5 - 0.3 * fast));
}

@fragment
fn glow(in: Spark) -> @location(0) vec4f { return vec4f(in.color * max(1 - dot(in.at, in.at), 0), 1); }
