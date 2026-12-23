#ifndef DREAM_KERN_H
#define DREAM_KERN_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

bool kd_add(uint64_t *r, uint64_t *a, uint64_t *b, size_t n);
bool kd_sub(uint64_t *r, uint64_t *a, uint64_t *b, size_t n);
bool kd_addto(uint64_t *r, uint64_t *a, size_t n);
bool kd_subfrom(uint64_t *r, uint64_t *a, size_t n);
uint64_t kd_mul1(uint64_t *r, uint64_t *a, size_t n, uint64_t f);
uint64_t kd_addmul1(uint64_t *r, uint64_t *a, size_t n, uint64_t f);
uint64_t kd_submul1(uint64_t *r, uint64_t *a, size_t n, uint64_t f);
uint64_t kd_shl(uint64_t *r, uint64_t *a, size_t n, uint32_t by);
uint64_t kd_shr(uint64_t *r, uint64_t *a, size_t n, uint32_t by);
uint64_t kd_div1(uint64_t *q, uint64_t *a, size_t n, uint64_t d);
uint64_t kd_mod1(uint64_t *a, size_t n, uint64_t d);
void kd_mul(uint64_t *r, uint64_t *a, size_t n, uint64_t *b, size_t m);
void kd_sqr(uint64_t *r, uint64_t *a, size_t n);
void kd_ntt(uint64_t *r, uint64_t *a, size_t n, uint64_t *b, size_t m);
void kd_div(uint64_t *q, uint64_t *u, size_t m, uint64_t *d, size_t n);

#ifdef __cplusplus
}
#endif

#endif
