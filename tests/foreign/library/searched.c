#include <stdint.h>
#include <stdio.h>
#include "searched.h"

#ifdef __APPLE__
#define NAME "_"
#else
#define NAME ""
#endif

typedef int32_t (*Finds)(uint64_t, size_t);

#if defined(__x86_64__)
#ifdef _WIN32
#define HIDDEN "%rcx"
#define CALLED "%r8"
#else
#define HIDDEN "%rdi"
#define CALLED "%rdx"
#endif
#define ENTER(what) ".text\n.globl " NAME "in_" what "\n" NAME "in_" what ":\npushq %rbp\nmovq %rsp, %rbp\nsubq $64, %rsp\n"
#define CALL "xorl %eax, %eax\ncallq *" CALLED "\n"
#define LEAVE "leaq (%rbp), %rsp\npopq %rbp\nretq\n"
#define WHOLE(r) __asm__(ENTER(#r) "movq %" #r ", -8(%rbp)\nmovq " HIDDEN ", %" #r "\nnotq %" #r "\n" CALL "movq -8(%rbp), %" #r "\n" LEAVE); int32_t in_##r(uint64_t, size_t, Finds);
#define REAL(r) __asm__(ENTER(#r) "movups %" #r ", -16(%rbp)\nmovq " HIDDEN ", %rax\nnotq %rax\nmovq %rax, %" #r "\n" CALL "movups -16(%rbp), %" #r "\n" LEAVE); int32_t in_##r(uint64_t, size_t, Finds);
#ifdef _WIN32
#define ALL(W, R) W(rbx) W(r12) W(r13) W(r14) W(r15) W(rsi) W(rdi) R(xmm6) R(xmm7) R(xmm8) R(xmm11) R(xmm15)
#else
#define ALL(W, R) W(rbx) W(r12) W(r13) W(r14) W(r15)
#endif
#elif defined(__aarch64__)
#define ENTER(what) ".text\n.p2align 2\n.globl " NAME "in_" what "\n" NAME "in_" what ":\nstp x29, x30, [sp, -32]!\nmov x29, sp\n"
#define LEAVE "ldp x29, x30, [sp], 32\nret\n"
#define WHOLE(r) __asm__(ENTER(#r) "str " #r ", [sp, 16]\nmvn " #r ", x0\nblr x2\nldr " #r ", [sp, 16]\n" LEAVE); int32_t in_##r(uint64_t, size_t, Finds);
#define REAL(r) __asm__(ENTER(#r) "str " #r ", [sp, 16]\nmvn x9, x0\nfmov " #r ", x9\nmov x9, 0\nblr x2\nldr " #r ", [sp, 16]\n" LEAVE); int32_t in_##r(uint64_t, size_t, Finds);
#define ALL(W, R) W(x19) W(x20) W(x24) W(x26) W(x27) W(x28) R(d8) R(d9) R(d12) R(d15)
#else
#define WHOLE(r)
#define REAL(r)
#define ALL(W, R)
#endif

ALL(WHOLE, REAL)

#define ASK(r) { #r, in_##r },
static const struct { const char *name; int32_t (*ask)(uint64_t, size_t, Finds); } places[] = { ALL(ASK, ASK) { 0, 0 } };

int main(void) {
	uint64_t mark = 0;
	int wrong = 0;
	for (int i = 0; places[i].name; i++) {
		uint64_t hidden = 0x5a17c3d200000000u + (uint64_t)i * 0x1357u;
		if (!places[i].ask(hidden, (size_t)&mark, finds)) printf("not found: %s\n", places[i].name), wrong++;
	}
	if (finds(0x1234567812345678u, (size_t)&mark)) puts("found what is nowhere"), wrong++;
	if (!wrong) puts("ok");
	return wrong;
}
