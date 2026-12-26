#version 460
#extension GL_GOOGLE_include_directive : require
#include "shared.glsl"
#include "drawn.glsl"
layout(location = 0) out vec3 normal;
layout(location = 1) out vec3 color;
layout(location = 2) out vec3 shade;

void main() {
    vec3 p = vec3((gl_VertexIndex & 1) == 0 ? -150.0 : 150.0, -21.0, (gl_VertexIndex & 2) == 0 ? 150.0 : -150.0);
    normal = vec3(0, 1, 0);
    color = vec3(0.5);
    shade = shaded(p);
    gl_Position = seen_by(p);
}
