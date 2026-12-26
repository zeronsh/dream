struct Seen { @builtin(position) at: vec4f, @location(0) uv: vec2f }
struct View { eye: vec3f, time: f32, sun: vec3f, ratio: f32 }

const FAR = 60.0;
const STEPS = 72u;
const ROCK = vec3f(0.42, 0.36, 0.31);
const GRASS = vec3f(0.24, 0.38, 0.16);
const SNOW = vec3f(0.90, 0.92, 0.96);

@group(0) @binding(0) var<uniform> view: View;
@group(0) @binding(1) var<uniform> by: vec4f;
@group(0) @binding(2) var first: texture_2d<f32>;
@group(0) @binding(3) var second: texture_2d<f32>;
@group(0) @binding(4) var smooth_: sampler;

@vertex
fn whole(@builtin(vertex_index) vertex: u32) -> Seen {
    let uv = vec2f(f32(vertex & 1), f32(vertex >> 1)) * 2;
    return Seen(vec4f(uv.x * 2 - 1, 1 - uv.y * 2, 0, 1), uv);
}

fn stirred(v: vec2u) -> f32 {
    var x = (v.x * 0x9e3779b9u) ^ (v.y * 0x85ebca6bu);
    x = (x ^ (x >> 15)) * 0xc2b2ae35u;
    x = (x ^ (x >> 13)) * 0x27d4eb2fu;
    return f32((x ^ (x >> 16)) >> 8) / 16777216;
}

fn noise(p: vec2f) -> f32 {
    let k = vec2u(floor(p) + 4096);
    let f = fract(p);
    let u = f * f * (3 - 2 * f);
    let low = mix(stirred(k), stirred(k + vec2u(1, 0)), u.x);
    let high = mix(stirred(k + vec2u(0, 1)), stirred(k + vec2u(1, 1)), u.x);
    return mix(low, high, u.y);
}

fn turned(p: vec2f) -> vec2f { return vec2f(p.x * 0.8 - p.y * 0.6, p.x * 0.6 + p.y * 0.8); }

fn hills(p: vec2f, rounds: u32) -> f32 {
    var at = p;
    var sum = 0.0;
    var part = 0.5;
    for (var i = 0u; i < rounds; i++) {
        sum += noise(at) * part;
        at = turned(at) * 2.03;
        part *= 0.5;
    }
    return sum;
}

fn ball(p: vec3f, radius: f32) -> f32 { return length(p) - radius; }

fn block(p: vec3f, half_: vec3f, round_: f32) -> f32 {
    let q = abs(p) - half_;
    return length(max(q, vec3f(0))) + min(max(max(q.x, q.y), q.z), 0) - round_;
}

fn melted(a: f32, b: f32, by: f32) -> f32 {
    let h = saturate(0.5 + (b - a) * 0.5 / by);
    return mix(b, a, h) - by * h * (1 - h);
}

fn away(p: vec3f, time: f32) -> f32 {
    let ground = (p.y - hills(p.xz * 0.35, 4) * 2.4) * 0.7;
    let near = vec3f((p.x + 104) % 8 - 4, p.y - 1.9, (p.z + 104) % 8 - 4);
    let tower = block(near, vec3f(0.5, 1.5, 0.5), 0.08);
    let bob = ball(near - vec3f(0, 2.3 + sin(time) * 0.3, 0), 0.55);
    return melted(ground, melted(tower, bob, 0.4), 0.5);
}

fn slope(p: vec3f, time: f32) -> vec3f {
    let by = vec2f(0.01, 0);
    return normalize(vec3f(
        away(p + by.xyy, time) - away(p - by.xyy, time),
        away(p + by.yxy, time) - away(p - by.yxy, time),
        away(p + by.yyx, time) - away(p - by.yyx, time)));
}

fn march(start: vec3f, along: vec3f, time: f32) -> f32 {
    var far = 0.05;
    for (var i = 0u; i < STEPS; i++) {
        let by = away(start + along * far, time);
        if by < 0.002 * far || far > FAR { break; }
        far += by;
    }
    return far;
}

fn lit(start: vec3f, sun: vec3f, time: f32) -> f32 {
    var light = 1.0;
    var far = 0.08;
    for (var i = 0u; i < 20; i++) {
        let by = away(start + sun * far, time);
        light = min(light, by * 9 / far);
        far += clamp(by, 0.06, 0.7);
        if light < 0.01 { break; }
    }
    return saturate(light);
}

fn open(p: vec3f, up: vec3f, time: f32) -> f32 {
    var hidden = 0.0;
    var part = 1.0;
    for (var k = 0u; k < 4; k++) {
        let far = 0.04 + f32(k) * 0.14;
        hidden += (far - away(p + up * far, time)) * part;
        part *= 0.7;
    }
    return saturate(1 - hidden * 1.3);
}

fn sky(along: vec3f, sun: vec3f) -> vec3f {
    let base = mix(vec3f(0.62, 0.74, 0.90), vec3f(0.16, 0.33, 0.66), sqrt(max(along.y, 0)));
    let near = max(dot(along, sun), 0);
    return base + vec3f(1, 0.72, 0.40) * (pow(near, 6) * 0.25 + pow(near, 240) * 2);
}

fn ground_of(p: vec3f, up: vec3f) -> vec3f {
    let grain = hills(p.xz * 5, 3);
    let steep = saturate((up.y - 0.55 + grain * 0.2) * 4);
    let cold = saturate((p.y - 1.5 + grain * 0.5) * 3);
    return mix(mix(ROCK, GRASS, steep), SNOW, cold * steep) * (0.7 + grain * 0.5);
}

fn ray(uv: vec2f, ratio: f32) -> vec3f {
    return normalize(vec3f((uv.x * 2 - 1) * ratio, 0.72 - uv.y * 2, 1.6));
}

@fragment
fn land(in: Seen) -> @location(0) vec4f {
    let along = ray(in.uv, view.ratio);
    let far = march(view.eye, along, view.time);
    let above = sky(along, view.sun);
    if far > FAR { return vec4f(above, 1); }
    let p = view.eye + along * far;
    let up = slope(p, view.time);
    let sunny = max(dot(up, view.sun), 0);
    var shade = 0.0;
    if sunny > 0 { shade = lit(p + up * 0.02, view.sun, view.time) * sunny; }
    let shine = pow(max(dot(up, normalize(view.sun - along)), 0), 40) * shade;
    let light = vec3f(1, 0.86, 0.68) * (shade * 1.9) + sky(up, view.sun) * (open(p, up, view.time) * 0.45);
    let color = ground_of(p, up) * light + shine * 0.3;
    return vec4f(mix(color, above, 1 - exp(far * far * -0.0009)), far / FAR);
}

fn cloud(p: vec2f, time: f32) -> f32 {
    let warp = vec2f(hills(p + time * 0.05, 3), hills(p + vec2f(5.2, 1.3), 3));
    return saturate((hills(p + warp * 1.4, 5) - 0.42) * 2.6);
}

@fragment
fn clouded(in: Seen) -> @location(0) vec4f {
    let seen = textureSampleLevel(first, smooth_, in.uv, 0);
    let along = ray(in.uv, view.ratio);
    if along.y < 0.02 || seen.w < 1 { return seen; }
    let p = along.xz * (2.2 / along.y) + view.eye.xz * 0.1;
    let thick = cloud(p, view.time);
    let toward = cloud(p + view.sun.xz * 0.35, view.time);
    let light = (1 - toward * 0.7) * (0.8 + pow(max(dot(along, view.sun), 0), 8) * 0.7);
    let covers = thick * saturate((along.y - 0.02) * 6);
    return vec4f(mix(seen.xyz, vec3f(1, 0.97, 0.92) * light, covers), 1);
}

fn bright(at: vec2f) -> vec4f {
    let c = textureSampleLevel(first, smooth_, at, 0).xyz;
    let by = dot(c, vec3f(0.2126, 0.7152, 0.0722));
    return vec4f(c * (max(by - 0.8, 0) / max(by, 0.0001)), 1) / (1 + by);
}

@fragment
fn glowing(in: Seen) -> @location(0) vec4f {
    let uv = in.uv;
    let d = by.xy;
    let near = bright(uv - d) + bright(uv + d * vec2f(1, -1)) + bright(uv + d * vec2f(-1, 1)) + bright(uv + d);
    let wide = bright(uv - vec2f(2 * d.x, 0)) + bright(uv + vec2f(2 * d.x, 0)) + bright(uv - vec2f(0, 2 * d.y)) + bright(uv + vec2f(0, 2 * d.y));
    let all = bright(uv) * 4 + near * 2 + wide;
    return all / max(all.w, 0.0001);
}

@fragment
fn blurred(in: Seen) -> @location(0) vec4f {
    var sum = textureSampleLevel(first, smooth_, in.uv, 0);
    var all = 1.0;
    for (var k = 1u; k < 9; k++) {
        let part = exp(f32(k * k) * -0.045);
        let far = by.xy * f32(k);
        sum += (textureSampleLevel(first, smooth_, in.uv + far, 0) + textureSampleLevel(first, smooth_, in.uv - far, 0)) * part;
        all += part * 2;
    }
    return sum / all;
}

fn hue_of(c: vec3f) -> vec3f {
    let most = max(max(c.x, c.y), c.z);
    let by = most - min(min(c.x, c.y), c.z);
    if by < 0.00001 { return vec3f(0, 0, most); }
    var hue = 4 + (c.x - c.y) / by;
    if most == c.x { hue = (c.y - c.z) / by; } else if most == c.y { hue = 2 + (c.z - c.x) / by; }
    return vec3f(fract(hue / 6), by / most, most);
}

fn color_of(h: vec3f) -> vec3f {
    let part = abs(fract(h.xxx + vec3f(0, 2.0 / 3, 1.0 / 3)) * 6 - 3) - 1;
    return mix(vec3f(1), saturate(part), h.y) * h.z;
}

fn filmed(x: vec3f) -> vec3f {
    return saturate((x * (x * 2.51 + 0.03)) / (x * (x * 2.43 + 0.59) + 0.14));
}

fn screened(x: vec3f) -> vec3f {
    return select(pow(x, vec3f(1 / 2.4)) * 1.055 - 0.055, x * 12.92, x <= vec3f(0.0031308));
}

fn graded(c: vec3f) -> vec3f {
    let h = hue_of(c);
    return screened(filmed(color_of(vec3f(h.x, min(h.y * 1.15, 1), h.z)) * 0.9));
}

@fragment
fn shown(in: Seen) -> @location(0) vec4f {
    let q = in.uv - 0.5;
    let off = q * 0.004;
    let split = vec3f(textureSampleLevel(first, smooth_, in.uv + off, 0).x, textureSampleLevel(first, smooth_, in.uv, 0).y, textureSampleLevel(first, smooth_, in.uv - off, 0).z);
    let grain = noise(in.at.xy * 0.9 + by.x * 37) * 0.02 - 0.01;
    let glow = textureSampleLevel(second, smooth_, in.uv, 0).xyz;
    return vec4f(graded((split + glow * 0.35) * (1 - dot(q, q) * 0.7)) + grain, 1);
}
