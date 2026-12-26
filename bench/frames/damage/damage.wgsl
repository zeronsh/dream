struct Shape { at: vec2f, half_: vec2f, radius: f32, clip: u32, color: u32, unused: u32 }
struct Seen { @builtin(position) at: vec4f, @location(0) @interpolate(flat, either) shape: u32 }

const GROUND = 0xffffffffu;
const TILE = 32.0;
const ROUND = 12.0;

@group(0) @binding(0) var<storage, read> pieces: array<vec2u>;
@group(0) @binding(1) var<storage, read> shapes: array<Shape>;
@group(0) @binding(2) var<storage, read> clips: array<vec4f>;
var<immediate> scale: vec2f;

@vertex
fn piece(@builtin(vertex_index) vertex: u32, @builtin(instance_index) instance: u32) -> Seen {
    let p = pieces[instance];
    var low = vec2f(vec2u(p.y & 0xffff, p.y >> 16)) * TILE;
    var high = low + TILE;
    if p.x != GROUND {
        let s = shapes[p.x];
        let k = clips[s.clip];
        low = max(max(low, s.at - s.half_ - 1), k.xy - k.zw - 1);
        high = max(min(min(high, s.at + s.half_ + 1), k.xy + k.zw + 1), low);
    }
    let at = select(high, low, vec2u(vertex & 1, vertex & 2) == vec2u(0));
    return Seen(vec4f(at.x * scale.x - 1, 1 - at.y * scale.y, 0, 1), p.x);
}

fn inside(p: vec2f, half_: vec2f, radius: f32) -> f32 {
    let q = abs(p) - half_ + radius;
    let away = length(max(q, vec2f(0))) + min(max(q.x, q.y), 0) - radius;
    return clamp(0.5 - away, 0, 1);
}

@fragment
fn colored(in: Seen) -> @location(0) vec4f {
    if in.shape == GROUND { return vec4f(0.95, 0.95, 0.96, 1); }
    let s = shapes[in.shape];
    let k = clips[s.clip];
    let p = in.at.xy;
    let color = unpack4x8unorm(s.color);
    return vec4f(color.xyz, color.w * inside(p - s.at, s.half_, s.radius) * inside(p - k.xy, k.zw, ROUND));
}
