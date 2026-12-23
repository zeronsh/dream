#version 450
struct Quad { vec2 at; vec2 size; vec4 from; vec4 fill; vec4 edge_color; float round; float edge; float soft; float kind; };
layout(std430, binding = 0) readonly buffer Quads { Quad all[]; };
layout(std430, binding = 1) readonly buffer Screen { vec2 screen; };
layout(location = 0) out vec2 inside;
layout(location = 1) out vec2 where;
layout(location = 2) flat out uint i;
void main() {
    Quad q = all[gl_InstanceIndex];
    vec2 unit = vec2(gl_VertexIndex & 1, gl_VertexIndex >> 1);
    float grow = q.kind == 0.0 ? 1.0 + q.soft : 0.0;
    vec2 size = q.size + 2.0 * grow;
    vec2 at = q.at - grow + unit * size;
    gl_Position = vec4(at.x / screen.x * 2.0 - 1.0, 1.0 - at.y / screen.y * 2.0, 0.0, 1.0);
    inside = unit * size - size / 2.0;
    where = q.from.xy + unit * q.from.zw;
    i = gl_InstanceIndex;
}
