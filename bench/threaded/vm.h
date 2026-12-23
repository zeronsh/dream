#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define OP(o,a,b,c) ((uint32_t)(o)|(uint32_t)(a)<<8|(uint32_t)(b)<<16|(uint32_t)(c)<<24)
enum { ADD, SUB, XOR, ADDI, SHR, JNZ, HALT, MUL };
static const uint32_t program[] = {
  OP(ADD,1,1,0), OP(XOR,2,2,1), OP(ADDI,3,3,7), OP(ADD,2,2,3), OP(SHR,4,2,3), OP(SUB,1,1,4), OP(ADDI,0,0,255), OP(JNZ,0,0,0), OP(HALT,0,0,0) };
static uint64_t r[256];
