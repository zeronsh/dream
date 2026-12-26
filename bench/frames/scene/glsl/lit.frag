#version 460
layout(location = 0) in vec3 normal;
layout(location = 1) in vec3 color;
layout(location = 2) in vec3 shade;
layout(location = 0) out vec4 shown;
layout(binding = 3) uniform sampler2DShadow shades;
layout(push_constant) uniform Given { layout(offset = 112) vec3 sun; float texel; };

void main() {
    vec2 at = vec2(shade.x * 0.5 + 0.5, 0.5 - shade.y * 0.5);
    float light = 1;
    if (at.x > 0 && at.x < 1 && at.y > 0 && at.y < 1) {
        light = 0;
        for (int y = -1; y < 2; y++)
            for (int x = -1; x < 2; x++) light += textureLod(shades, vec3(at + vec2(x, y) * texel, shade.z - 0.002), 0);
        light /= 9;
    }
    shown = vec4(color * (0.25 + 0.75 * light * max(-dot(normalize(normal), sun), 0)), 1);
}
