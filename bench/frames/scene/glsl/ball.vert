#version 460
#extension GL_GOOGLE_include_directive : require
#include "shared.glsl"
#include "drawn.glsl"
layout(std430, binding = 0) readonly buffer Corners { vec4 corners[]; };
layout(std430, binding = 1) readonly buffer Seen { uint seen[]; };
layout(std430, binding = 2) readonly buffer Objects { Object objects[]; };
layout(location = 0) out vec3 normal;
layout(location = 1) out vec3 color;
layout(location = 2) out vec3 shade;

void main() {
    Object o = objects[seen[gl_InstanceIndex]];
    normal = corners[gl_VertexIndex].xyz;
    vec3 p = vec3(o.x, o.y, o.z) + normal * o.size;
    color = vec3(o.color & 255, o.color >> 8 & 255, o.color >> 16 & 255) / 255.0;
    shade = shaded(p);
    gl_Position = seen_by(p);
}
