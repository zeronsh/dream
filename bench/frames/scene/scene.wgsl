struct Object { x: f32, y: f32, z: f32, size: f32, u: f32, v: f32, w: f32, color: u32 }
struct Draw { count: u32, copies: atomic<u32>, first: u32, base: u32, first_copy: u32 }
struct Moved {
    right: vec4f, up: vec4f, ahead: vec4f, sides: vec4f, sun_right: vec4f, sun_up: vec4f,
    step: f32, far: f32, shade: f32, count: u32,
}
struct Drawn {
    right: vec4f, up: vec4f, ahead: vec4f, lens: vec4f, sun_right: vec4f, sun_up: vec4f, sun_ahead: vec4f,
    sun: vec3f, texel: f32,
}

@group(0) @binding(0) var<storage, read_write> objects: array<Object>;
@group(0) @binding(1) var<storage, read_write> nears: array<Draw, 4>;
@group(0) @binding(2) var<storage, read_write> darks: array<Draw, 2>;
@group(0) @binding(3) var<storage, read_write> seen: array<u32>;
@group(0) @binding(4) var<storage, read_write> casts: array<u32>;
var<immediate> moved: Moved;

const BOX = vec3f(120, 20, 120);

fn over(row: vec4f, p: vec3f) -> f32 { return dot(row, vec4f(p, 1)); }

@compute @workgroup_size(64)
fn step(@builtin(global_invocation_id) id: vec3u) {
    let i = id.x;
    if i >= moved.count { return; }
    let o = objects[i];
    var speed = vec3f(o.u, o.v, o.w);
    var p = vec3f(o.x, o.y, o.z) + speed * moved.step;
    speed = select(speed, -speed, abs(p) > BOX);
    p = clamp(p, -BOX, BOX);
    objects[i].x = p.x;
    objects[i].y = p.y;
    objects[i].z = p.z;
    objects[i].u = speed.x;
    objects[i].v = speed.y;
    objects[i].w = speed.z;
    let x = abs(over(moved.right, p));
    let y = abs(over(moved.up, p));
    let z = over(moved.ahead, p);
    let s = moved.sides;
    if z > -o.size && z < moved.far && x * s.x - z * s.y < o.size && y * s.z - z * s.w < o.size {
        let part = o.size / max(z, 0.5);
        let mesh = select(select(select(3u, 2u, part > 0.008), 1u, part > 0.02), 0u, part > 0.06);
        seen[mesh * moved.count + atomicAdd(&nears[mesh].copies, 1)] = i;
    }
    let edge = 1 + o.size * moved.shade;
    if abs(over(moved.sun_right, p)) < edge && abs(over(moved.sun_up, p)) < edge {
        let mesh = select(1u, 0u, o.size > 0.6);
        casts[mesh * moved.count + atomicAdd(&darks[mesh].copies, 1)] = i;
    }
}

struct Seen {
    @builtin(position) at: vec4f,
    @location(0) normal: vec3f,
    @location(1) color: vec3f,
    @location(2) shade: vec3f,
}

@group(0) @binding(0) var<storage, read> corners: array<vec4f>;
@group(0) @binding(1) var<storage, read> shown: array<u32>;
@group(0) @binding(2) var<storage, read> things: array<Object>;
@group(1) @binding(0) var shades: texture_depth_2d;
@group(1) @binding(1) var compares: sampler_comparison;
var<immediate> drawn: Drawn;

fn shaded(p: vec3f) -> vec3f {
    return vec3f(over(drawn.sun_right, p), over(drawn.sun_up, p), over(drawn.sun_ahead, p));
}

fn seen_by(p: vec3f) -> vec4f {
    let z = over(drawn.ahead, p);
    return vec4f(over(drawn.right, p) * drawn.lens.x, over(drawn.up, p) * drawn.lens.y, z * drawn.lens.z + drawn.lens.w, z);
}

@vertex
fn ball(@builtin(vertex_index) vertex: u32, @builtin(instance_index) instance: u32) -> Seen {
    let o = things[shown[instance]];
    let normal = corners[vertex].xyz;
    let p = vec3f(o.x, o.y, o.z) + normal * o.size;
    let color = vec3f(vec3u(o.color, o.color >> 8, o.color >> 16) & vec3u(255)) / 255;
    return Seen(seen_by(p), normal, color, shaded(p));
}

@vertex
fn ground(@builtin(vertex_index) vertex: u32) -> Seen {
    let p = vec3f(select(150.0, -150.0, (vertex & 1) == 0), -21, select(-150.0, 150.0, (vertex & 2) == 0));
    return Seen(seen_by(p), vec3f(0, 1, 0), vec3f(0.5), shaded(p));
}

@vertex
fn shadow(@builtin(vertex_index) vertex: u32, @builtin(instance_index) instance: u32) -> @builtin(position) vec4f {
    let o = things[shown[instance]];
    return vec4f(shaded(vec3f(o.x, o.y, o.z) + corners[vertex].xyz * o.size), 1);
}

@fragment
fn lit(in: Seen) -> @location(0) vec4f {
    let at = vec2f(in.shade.x * 0.5 + 0.5, 0.5 - in.shade.y * 0.5);
    var light = 1.0;
    if at.x > 0 && at.x < 1 && at.y > 0 && at.y < 1 {
        light = 0;
        for (var y = -1; y < 2; y++) {
            for (var x = -1; x < 2; x++) {
                light += textureSampleCompareLevel(shades, compares, at + vec2f(vec2i(x, y)) * drawn.texel, in.shade.z - 0.002);
            }
        }
        light /= 9;
    }
    return vec4f(in.color * (0.25 + 0.75 * light * max(-dot(normalize(in.normal), drawn.sun), 0)), 1);
}
