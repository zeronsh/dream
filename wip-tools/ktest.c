#include <gmp.h>
#include <time.h>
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

#define N 4200
#define BAD(...) do{printf(__VA_ARGS__);puts("");if(++bad>10)return 1;}while(0)
int main(int c,char**v){U secs=c>1?atol(v[1]):10,maxn=c>2?atol(v[2]):60;if(c>3)X^=atol(v[3])*0x9E3779B97F4A7C15ull;int bad=0;U cases=0;alarm(secs*3+60);
static mp_limb_t a[2*N],b[2*N],r[2*N],s[2*N],q[2*N],p[2*N],w[2*N];time_t t0=time(0);
while(time(0)-t0<(long)secs)for(int z=0;z<(maxn>300?3:200);z++){U n=1+(rnd()>>30)%maxn,m=1+(rnd()>>30)%n;if((rnd()>>62)==0)m=n;nasty(a,n);nasty(b,n);cases++;
 memset(r,0x55,8*2*N);memcpy(s,r,sizeof s);
 if((kd_add(r,a,b,n)&1)!=mpn_add_n(s,a,b,n)||memcmp(r,s,8*(n+1)))BAD("add %lu",n);
 if((kd_sub(r,a,b,n)&1)!=mpn_sub_n(s,a,b,n)||memcmp(r,s,8*(n+1)))BAD("sub %lu",n);
 if((kd_addto(r,b,n)&1)!=mpn_add_n(s,s,b,n)||memcmp(r,s,8*(n+1)))BAD("addto %lu",n);
 if((kd_subfrom(r,a,n)&1)!=mpn_sub_n(s,s,a,n)||memcmp(r,s,8*(n+1)))BAD("subfrom %lu",n);
 U f=(rnd()>>61)?rnd():~0ull;
 if(kd_mul1(r,a,n,f)!=mpn_mul_1(s,a,n,f)||memcmp(r,s,8*(n+1)))BAD("mul1 %lu",n);
 if(kd_addmul1(r,b,n,f)!=mpn_addmul_1(s,b,n,f)||memcmp(r,s,8*(n+1)))BAD("addmul1 %lu",n);
 if(kd_submul1(r,a,n,f)!=mpn_submul_1(s,a,n,f)||memcmp(r,s,8*(n+1)))BAD("submul1 %lu",n);
 unsigned sh=1+(rnd()>>30)%63;if(kd_shl(r,a,n,sh)!=mpn_lshift(s,a,n,sh)||memcmp(r,s,8*(n+1)))BAD("shl %lu",n);
 if(kd_shr(r,a,n,sh)!=mpn_rshift(s,a,n,sh)||memcmp(r,s,8*(n+1)))BAD("shr %lu",n);
 U d=rnd()>>(rnd()>>58);if((rnd()>>62)==0)d=~0ull>>(rnd()>>58);if(!d)d=1;
 U x=kd_div1(q,a,n,d);if(x!=mpn_divrem_1(p,0,a,n,d)||memcmp(p,q,8*n)||kd_mod1(a,n,d)!=x)BAD("div1 %lu %lu",n,d);
 kd_mul(r,a,n,b,m);mpn_mul(s,a,n,b,m);if(memcmp(r,s,8*(n+m)))BAD("mul %lu %lu",n,m);
 kd_sqr(r,a,n);mpn_sqr(s,a,n);if(memcmp(r,s,16*n))BAD("sqr %lu",n);
 if((rnd()>>62)==0&&n+m>4){kd_ntt(r,a,n,b,m);mpn_mul(s,a,n,b,m);if(memcmp(r,s,8*(n+m)))BAD("ntt %lu %lu",n,m);}
 if(m>=2){b[m-1]|=1ull<<63;if((rnd()>>62)==0)memcpy(a+n-m,b,8*m),a[n-m]-=rnd()>>63;a[n]=0;memcpy(w,a,8*(n+1));memset(q,0x33,8*(n+3));memset(p,0x33,8*(n+3));kd_div(q,w,n+1-m,b,m);p[n-m+1-0]=0x3333333333333333ull;mpn_tdiv_qr(p,r,0,a,n,b,m);if(memcmp(p,q,8*(n-m+1))||memcmp(r,w,8*m))BAD("div %lu %lu",n,m);}
}printf("%lu cases, %d bad\n",cases,bad);return bad;}
