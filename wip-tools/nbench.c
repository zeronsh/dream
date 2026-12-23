#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <stdint.h>
#include <sys/syscall.h>
#include <linux/perf_event.h>
#include <sys/ioctl.h>
static int fd[2];
static void op(void){for(int k=0;k<2;k++){struct perf_event_attr a;memset(&a,0,sizeof a);a.size=sizeof a;a.type=PERF_TYPE_HARDWARE;a.config=k?PERF_COUNT_HW_INSTRUCTIONS:PERF_COUNT_HW_CPU_CYCLES;a.exclude_kernel=1;a.exclude_hv=1;fd[k]=syscall(SYS_perf_event_open,&a,0,-1,-1,0);}}
static uint64_t rd(int k){uint64_t v=0;if(read(fd[k],&v,8)!=8)exit(3);return v;}
static mp_limb_t *mk(size_t n){mp_limb_t*p=aligned_alloc(64,(n+64)*8);mpn_random(p,n);return p;}

extern char kd_add(void*,void*,void*,size_t),kd_sub(void*,void*,void*,size_t);
extern uint64_t kd_mul1(void*,void*,size_t,uint64_t),kd_addmul1(void*,void*,size_t,uint64_t),kd_submul1(void*,void*,size_t,uint64_t);
extern void kd_mul(void*,void*,size_t,void*,size_t);
static int bad;
#define T(name,per,body) {uint64_t bc=~0ull,bi=~0ull;long it=1;for(int round=0;round<9;){uint64_t i0=rd(1),c0=rd(0);for(long z=0;z<it;z++){body;}uint64_t c1=rd(0),i1=rd(1);if(c1-c0<1000000&&it<1<<24&&round==0){it*=2;continue;}round++;if((c1-c0)/it<bc)bc=(c1-c0)/it,bi=(i1-i0)/it;if(c1-c0>200000000ull)break;}C[w]=bc/(double)(per);I[w]=bi/(double)(per);w^=1;if(!w)printf("%-8s %7zu  %9.3f c/l %6.2f i/l   gmp %9.3f c/l %6.2f i/l   %5.2f\n",name,n,C[0],I[0],C[1],I[1],C[0]/C[1]);fflush(stdout);}
#define P(name,per,x,y) if(!*only||!strcmp(only,name)){T(name,per,x) T(name,per,y)}

extern void kd_ntt(void*,void*,size_t,void*,size_t,void*,size_t);
int main(int c,char**v){op();double C[2],I[2];int w=0;size_t deflt[]={32,64,96,128,192,256,384,512,1000,2000,5000,10000,30000,100000,300000,1000000};int ns=c>1?c-1:16;
for(int k=0;k<ns;k++){size_t n=c>1?strtoul(v[k+1],0,10):deflt[k];size_t sz=(n*2+200)*8*6+100000;char*room=aligned_alloc(64,(sz+63)&~63ull);
mp_limb_t*a=mk(n+8),*b=mk(n+8),*r=mk(2*n+8),*s=mk(2*n+8);a[n-1]|=1ull<<63;b[n-1]|=1ull<<63;
kd_ntt(r,a,n,b,n,room,sz);mpn_mul_n(s,a,b,n);if(memcmp(r,s,16*n))puts("WRONG");
T("ntt",(double)n,kd_ntt(r,a,n,b,n,room,sz)) T("ntt",(double)n,mpn_mul_n(r,a,b,n))
kd_ntt(r,a,n,a,n,room,sz);mpn_sqr(s,a,n);if(memcmp(r,s,16*n))puts("WRONG");
T("sqr",(double)n,kd_ntt(r,a,n,a,n,room,sz)) T("sqr",(double)n,mpn_sqr(r,a,n))
free(room);free(a);free(b);free(r);free(s);}return bad;}
