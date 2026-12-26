struct Object { float x, y, z, size, u, v, w; uint color; };

float over(vec4 row, vec3 p) { return dot(row, vec4(p, 1)); }
