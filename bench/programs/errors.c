#include <stdint.h>
#include <stdio.h>
#define N __attribute__((noinline))
typedef uint64_t u; typedef struct { int k; u v; } F;
N static int leaf(u x,u*o){ if(x==0x1234567){*o=x;return 1;} *o=x*0x9E3779B97F4A7C15ull; return 0; }
N static int mid(u x,u*o){ u a,b; if(leaf(x,&a)){*o=a;return 1;} if(leaf(a^1,&b)){*o=b;return 1;} *o=a+b; return 0; }
N static int top(u x,u*o){ u a,b; if(mid(x,&a)){*o=a;return 1;} if(mid(x+1,&b)){*o=b;return 1;} *o=a^b; return 0; }
N static int risky(u x,u*o){ *o=x; if(x%3==0) return 1; if(x%3==1) return 2; return 0; }
N static int pass(u x,u*o){ u a; int e=risky(x,&a); if(e){*o=a;return e;} *o=a+1; return 0; }
int main(int c,char**v){ u h=1,o; if(c>1){ for(u i=0;i<200000000ull;i++){ int e=pass(i,&o); h+= e==2? o^1:o; } } else for(u i=0;i<50000000ull;i++){ top(h,&o); h=o; } printf("%llu\n",(unsigned long long)h); }
