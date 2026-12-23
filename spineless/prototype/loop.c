#include <stdint.h>
typedef int32_t i32;
i32 up(i32*restrict nat,const i32*restrict rel,i32 x,i32 d){i32 e;do{nat[(uint32_t)x]+=d;e=x;x+=rel[(uint32_t)x];}while(x>=0);return e;}
i32 up2(i32*restrict nat,const i32*restrict rel,i32 x,i32 d){do{nat[(uint32_t)x]+=d;x=(i32)((uint32_t)x+(uint32_t)rel[(uint32_t)x]);}while(x>=0);return x;}
