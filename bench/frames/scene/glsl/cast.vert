#version 460
#extension GL_GOOGLE_include_directive : require
#include "shared.glsl"
#include "drawn.glsl"
layout(std430, binding = 0) readonly buffer Corners { vec4 corners[]; };
layout(std430, binding = 1) readonly buffer Seen { uint seen[]; };
layout(std430, binding = 2) readonly buffer Objects { Object objects[]; };

void main() {
    Object o = objects[seen[gl_InstanceIndex]];
    gl_Position = vec4(shaded(vec3(o.x, o.y, o.z) + corners[gl_VertexIndex].xyz * o.size), 1);
}
