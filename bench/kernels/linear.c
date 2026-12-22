#include "common.h"

KERNEL float dot_f32(const float *a, const float *b, size_t n) {
    float s = 0;
    for (size_t i = 0; i < n; i++) s += a[i] * b[i];
    return s;
}

KERNEL int32_t dot_i32(const int32_t *a, const int32_t *b, size_t n) {
    uint32_t s = 0;
    for (size_t i = 0; i < n; i++) s += (uint32_t)a[i] * (uint32_t)b[i];
    return (int32_t)s;
}

KERNEL void axpy_f32(float k, const float *restrict x, const float *restrict y, float *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = k * x[i] + y[i];
}

KERNEL void axpy_f64(double k, const double *restrict x, const double *restrict y, double *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = k * x[i] + y[i];
}

KERNEL void triad_i32(const int32_t *restrict x, const int32_t *restrict y, int32_t k, int32_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++) out[i] = (int32_t)((uint32_t)x[i] + (uint32_t)k * (uint32_t)y[i]);
}

KERNEL void matvec_f32(const float *restrict a, const float *restrict x, float *restrict y, size_t side) {
    for (size_t r = 0; r < side; r++) {
        float s = 0;
        for (size_t c = 0; c < side; c++) s += a[r * side + c] * x[c];
        y[r] = s;
    }
}

KERNEL void vecmat_f32(const float *restrict a, const float *restrict x, float *restrict y, size_t side) {
    for (size_t c = 0; c < side; c++) y[c] = 0;
    for (size_t r = 0; r < side; r++)
        for (size_t c = 0; c < side; c++) y[c] += a[r * side + c] * x[r];
}

KERNEL void matmul_f32(const float *restrict a, const float *restrict b, float *restrict c, size_t side) {
    for (size_t i = 0; i < side * side; i++) c[i] = 0;
    for (size_t i = 0; i < side; i++)
        for (size_t k = 0; k < side; k++) {
            float x = a[i * side + k];
            for (size_t j = 0; j < side; j++) c[i * side + j] += x * b[k * side + j];
        }
}

KERNEL void matmul_i32(const int32_t *restrict a, const int32_t *restrict b, int32_t *restrict c, size_t side) {
    for (size_t i = 0; i < side; i++)
        for (size_t j = 0; j < side; j++) {
            uint32_t s = 0;
            for (size_t k = 0; k < side; k++) s += (uint32_t)a[i * side + k] * (uint32_t)b[k * side + j];
            c[i * side + j] = (int32_t)s;
        }
}

KERNEL void mat4_mul(const Mat4 *restrict a, const Mat4 *restrict b, Mat4 *restrict c, size_t n) {
    for (size_t m = 0; m < n; m++)
        for (int i = 0; i < 4; i++)
            for (int j = 0; j < 4; j++) {
                float s = 0;
                for (int k = 0; k < 4; k++) s += a[m][i][k] * b[m][k][j];
                c[m][i][j] = s;
            }
}

KERNEL void mat3_apply(const float m[3][3], const Vec3 *restrict v, Vec3 *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        for (int r = 0; r < 3; r++) out[i][r] = m[r][0] * v[i][0] + m[r][1] * v[i][1] + m[r][2] * v[i][2];
}

KERNEL void transpose_f32(const float *restrict a, float *restrict b, size_t side) {
    for (size_t r = 0; r < side; r++)
        for (size_t c = 0; c < side; c++) b[c * side + r] = a[r * side + c];
}

static const float rotation[3][3] = { { 0.5f, 1.5f, -2.0f }, { 1.0f, -0.25f, 3.0f }, { -1.0f, 0.75f, 0.5f } };

MAIN(
    VALUE("dot_f32", bits32(dot_f32(d.f1, d.f2, n)))
    VALUE("dot_i32", (uint32_t)dot_i32(d.i1, d.i2, n))
    EFFECT("axpy_f32", axpy_f32(1.5f, d.f1, d.f2, d.f3, n))
    EFFECT("axpy_f64", axpy_f64(1.5, d.d1, d.d2, d.d3, n))
    EFFECT("triad_i32", triad_i32(d.i1, d.i2, (int32_t)r, d.i3, n))
    EFFECT("matvec_f32", matvec_f32(d.f1, d.f2, d.f3, side))
    EFFECT("vecmat_f32", vecmat_f32(d.f1, d.f2, d.f3, side))
    EFFECT("matmul_f32", matmul_f32(d.f1, d.f2, d.f3, side))
    EFFECT("matmul_i32", matmul_i32(d.i1, d.i2, d.i3, side))
    EFFECT("mat4_mul", mat4_mul(d.m1, d.m2, d.m3, n / 16))
    EFFECT("mat3_apply", mat3_apply(rotation, d.v1, d.v2, n / 3))
    EFFECT("transpose_f32", transpose_f32(d.f1, d.f3, side))
)
