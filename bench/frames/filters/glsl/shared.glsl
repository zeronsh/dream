layout(local_size_x = 8, local_size_y = 8) in;

vec2 middle(ivec2 size) { return (vec2(gl_GlobalInvocationID.xy) + 0.5) / vec2(size); }
