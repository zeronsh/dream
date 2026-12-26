struct Lifted { shift: vec2f, zoom: f32 }

@group(0) @binding(0) var taken: texture_2d<f32>;
@group(0) @binding(1) var near: sampler;
@group(0) @binding(2) var target_: texture_storage_2d<rgba16float, write>;
@group(0) @binding(2) var shown: texture_storage_2d<rgba8unorm, write>;
@group(0) @binding(3) var other: texture_2d<f32>;
var<immediate> given: Lifted;

fn middle(spot: vec2u, size: vec2u) -> vec2f { return (vec2f(spot) + 0.5) / vec2f(size); }
fn taste(at: vec2f) -> vec4f { return textureSampleLevel(taken, near, at, 0); }

@compute @workgroup_size(8, 8)
fn lifted(@builtin(global_invocation_id) id: vec3u) {
    let color = taste(middle(id.xy, textureDimensions(target_)) * given.zoom + given.shift).xyz;
    textureStore(target_, id.xy, vec4f(color * color * 4, 1));
}

@compute @workgroup_size(8, 8)
fn halved(@builtin(global_invocation_id) id: vec3u) {
    let at = middle(id.xy, textureDimensions(target_));
    let by = 1 / vec2f(textureDimensions(taken));
    let corners = taste(at - by) + taste(at + vec2f(by.x, -by.y)) + taste(at + vec2f(-by.x, by.y)) + taste(at + by);
    textureStore(target_, id.xy, (taste(at) * 4 + corners) / 8);
}

@compute @workgroup_size(8, 8)
fn joined(@builtin(global_invocation_id) id: vec3u) {
    let at = middle(id.xy, textureDimensions(target_));
    let by = 1 / vec2f(textureDimensions(taken));
    let half = by * 0.5;
    let sides = taste(at - vec2f(by.x, 0)) + taste(at + vec2f(by.x, 0)) + taste(at - vec2f(0, by.y)) + taste(at + vec2f(0, by.y));
    let corners = taste(at - half) + taste(at + vec2f(half.x, -half.y)) + taste(at + vec2f(-half.x, half.y)) + taste(at + half);
    textureStore(target_, id.xy, (sides + corners * 2) / 12 + textureLoad(other, id.xy, 0) * 0.5);
}

@compute @workgroup_size(8, 8)
fn finished(@builtin(global_invocation_id) id: vec3u) {
    let spot = id.xy;
    let size = textureDimensions(shown);
    let sides = textureLoad(other, vec2u(max(spot.x, 1) - 1, spot.y), 0).xyz + textureLoad(other, vec2u(min(spot.x + 1, size.x - 1), spot.y), 0).xyz
        + textureLoad(other, vec2u(spot.x, max(spot.y, 1) - 1), 0).xyz + textureLoad(other, vec2u(spot.x, min(spot.y + 1, size.y - 1)), 0).xyz;
    let color = max(textureLoad(other, spot, 0).xyz * 1.8 - sides * 0.2, vec3f(0)) + taste(middle(spot, size)).xyz * 0.25;
    textureStore(shown, spot, vec4f(sqrt(color / (color + 1)), 1));
}
