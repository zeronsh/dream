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

#include <signal.h>
typedef unsigned long U; typedef mp_limb_t*P;
extern char kd_add(P,P,P,U),kd_sub(P,P,P,U),kd_addto(P,P,U),kd_subfrom(P,P,U);
extern U kd_mul1(P,P,U,U),kd_addmul1(P,P,U,U),kd_submul1(P,P,U,U),kd_shl(P,P,U,unsigned),kd_shr(P,P,U,unsigned),kd_div1(P,P,U,U),kd_mod1(P,U,U);
extern void kd_mul(P,P,U,P,U),kd_sqr(P,P,U),kd_ntt(P,P,U,P,U),kd_div(P,P,U,P,U);
static U X=88172645463325252ull;static U rnd(void){X^=X<<13;X^=X>>7;X^=X<<17;return X*0x9E3779B97F4A7C15ull;}
static void nasty(P a,U n){int k=rnd()>>60;for(U i=0;i<n;i++)a[i]=k<4?rnd():k<6?~0ull:k<8?0:0;
 if(k>=8&&k<12){for(U i=0;i<n;){U r=1+(rnd()>>32)%(n<8?n:n/2+1);int one=rnd()>>63;for(U j=0;j<r&&i<n;j++,i++)a[i]=one?~0ull:0;}for(int t=0;t<3;t++)a[(rnd()>>20)%n]^=1ull<<(rnd()>>58);}
 if(k>=12&&k<14)a[(rnd()>>20)%n]=1ull<<(rnd()>>58); if(k>=14)mpn_random2(a,n);}

#define T(name,per,body) {U bc=~0ull,bi=~0ull;long it=1;for(int round=0;round<7;){U i0=rd(1),c0=rd(0);for(long z=0;z<it;z++){body;}U c1=rd(0),i1=rd(1);if(c1-c0<LIM&&it<1<<24&&round==0){it*=2;continue;}round++;if((c1-c0)/it<bc)bc=(c1-c0)/it,bi=(i1-i0)/it;if(c1-c0>200000000ull)break;}C[w]=bc/(double)(per);I[w]=bi/(double)(per);w^=1;if(!w)printf("%-8s %7zu  %10.3f c/l %8.2f i/l   gmp %10.3f c/l %8.2f i/l   %5.2f\n",name,n,C[0],I[0],C[1],I[1],C[0]/C[1]);fflush(stdout);}
#define Q(name,per,x,y) if(!*only||strstr(only,"," name ",")){T(name,per,x) T(name,per,y)}
static U LIM=400000;
int main(int c,char**v){op();double C[2],I[2];int w=0;const char*only=c>1?v[1]:"";size_t deflt[]={1,2,3,4,6,8,12,16,24,32,64,128,1000};int ns=c>2?c-2:13;
for(int k=0;k<ns;k++){size_t n=c>2?strtoul(v[k+2],0,10):deflt[k];
P a=mk(n*2+8),b=mk(n+8),r=mk(2*n+8),q=mk(2*n+8),s=mk(2*n+8);a[n-1]|=1ull<<63;b[n-1]|=1ull<<63;a[2*n]=0;
Q("add",n,kd_add(r,a,b,n),mpn_add_n(r,a,b,n)) Q("sub",n,kd_sub(r,a,b,n),mpn_sub_n(r,a,b,n)) Q("mul1",n,kd_mul1(r,a,n,b[0]),mpn_mul_1(r,a,n,b[0]))
Q("addmul1",n,kd_addmul1(r,a,n,b[0]),mpn_addmul_1(r,a,n,b[0])) Q("submul1",n,kd_submul1(r,a,n,b[0]),mpn_submul_1(r,a,n,b[0]))
Q("shl",n,kd_shl(r,a,n,13),mpn_lshift(r,a,n,13)) Q("shr",n,kd_shr(r,a,n,13),mpn_rshift(r,a,n,13))
Q("div1",n,kd_div1(q,a,n,b[0]|1ull<<63),mpn_divrem_1(q,0,a,n,b[0]|1ull<<63)) Q("div1s",n,kd_div1(q,a,n,b[0]>>9),mpn_divrem_1(q,0,a,n,b[0]>>9))
Q("mul",(double)n,kd_mul(r,a,n,b,n),mpn_mul_n(r,a,b,n)) Q("sqr",(double)n,kd_sqr(r,a,n),mpn_sqr(r,a,n)) Q("ntt",(double)n,kd_ntt(r,a,n,b,n),mpn_mul_n(r,a,b,n)) Q("nsqr",(double)n,kd_ntt(r,a,n,a,n),mpn_sqr(r,a,n))
if(n>1)Q("div",(double)n,(memcpy(s,a,16*n+8),kd_div(q,s,n+1,b,n)),(memcpy(s,a,16*n+8),mpn_tdiv_qr(q,r,0,s,2*n,b,n)))
free(a);free(b);free(r);free(q);free(s);}return 0;}
