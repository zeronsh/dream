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
int main(int c,char**v){op();size_t n=c>1?strtoul(v[1],0,10):32;const char*only=c>2?v[2]:"";
mp_limb_t*a=mk(n*2+8),*b=mk(n+8),*r=mk(2*n+8),*q=mk(2*n+8),*sc=mk(4*n+64);a[2*n-1]|=1ull<<63;b[n-1]|=1ull<<63;a[n-1]|=1ull<<63;
#define T(name,per,body) if(!*only||!strcmp(only,name)){uint64_t bc=~0ull,bi=~0ull;long it=1;for(int round=0;round<9;){uint64_t i0=rd(1),c0=rd(0);for(long z=0;z<it;z++){body;}uint64_t c1=rd(0),i1=rd(1);if(c1-c0<3000000&&it<1<<24&&round==0){it*=2;continue;}round++;if((c1-c0)/it<bc)bc=(c1-c0)/it,bi=(i1-i0)/it;if(c1-c0>400000000ull)break;}printf("%-8s %8zu %12llu cyc %9.3f c/l %9.3f i/l\n",name,n,(unsigned long long)bc,bc/(double)(per),bi/(double)(per));fflush(stdout);}
T("add_n",n,mpn_add_n(r,a,b,n)) T("sub_n",n,mpn_sub_n(r,a,b,n)) T("mul_1",n,mpn_mul_1(r,a,n,b[0])) T("addmul_1",n,mpn_addmul_1(r,a,n,b[0])) T("submul_1",n,mpn_submul_1(r,a,n,b[0]))
T("lshift",n,mpn_lshift(r,a,n,13)) T("div_1",n,mpn_divrem_1(q,0,a,n,b[0])) 
T("mul_n",(double)n,mpn_mul_n(r,a,b,n)) T("sqr",(double)n,mpn_sqr(r,a,n)) T("tdiv_qr",(double)n,mpn_tdiv_qr(q,r,0,a,2*n,b,n))
if(!*only||!strcmp(only,"str")){mpz_t x,y;mpz_init(x);mpz_init(y);mpz_import(x,n,-1,8,0,0,a);char*s=malloc(n*20+10);T("to_str",n,mpz_get_str(s,10,x)) T("from_str",n,mpz_set_str(y,s,10))}
return 0;}
