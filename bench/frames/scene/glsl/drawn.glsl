layout(push_constant) uniform Given { vec4 right, up, ahead, lens, sun_right, sun_up, sun_ahead; };

vec3 shaded(vec3 p) { return vec3(over(sun_right, p), over(sun_up, p), over(sun_ahead, p)); }

vec4 seen_by(vec3 p) {
    float z = over(ahead, p);
    return vec4(over(right, p) * lens.x, over(up, p) * lens.y, z * lens.z + lens.w, z);
}
