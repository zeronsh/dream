#version 460
layout(std430, binding = 0) readonly buffer Particles { vec4 particles[]; };
layout(push_constant) uniform Given { vec2 scale, size; };
layout(location = 0) out vec2 at;
layout(location = 1) out vec3 color;
const vec2 CORNERS[3] = { vec2(-1.732, -1), vec2(1.732, -1), vec2(0, 2) };

void main() {
    vec4 p = particles[gl_VertexIndex / 3];
    at = CORNERS[gl_VertexIndex % 3];
    float fast = min(dot(p.zw, p.zw) / 100, 1);
    color = vec3(0.1 + 0.6 * fast, 0.2 + 0.2 * fast, 0.5 - 0.3 * fast);
    gl_Position = vec4((p.xy * (2.0 / 512) - 1) * scale + at * size, 0, 1);
}
