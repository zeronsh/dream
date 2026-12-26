#version 460
layout(location = 0) in vec2 at;
layout(location = 1) in vec3 color;
layout(location = 0) out vec4 shown;

void main() { shown = vec4(color * max(1 - dot(at, at), 0), 1); }
