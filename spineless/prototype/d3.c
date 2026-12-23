#include "count.h"
#include <immintrin.h>
typedef int32_t i32; typedef uint32_t u32; typedef uint64_t u64; typedef uint8_t u8;
#define L 8
static u32 B; static u32 *owner; static u8 *isleaf, *isum;
static u64 rs=88172645463325252ull; static u64 rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static void *al(size_t n){void*p=aligned_alloc(64,(n+63)/64*64);memset(p,0,(n+63)/64*64);return p;}
static i32 *leafv;
static i32 hmax(const i32*p){__m256i v=_mm256_load_si256((void*)p);__m128i x=_mm_max_epi32(_mm256_castsi256_si128(v),_mm256_extracti128_si256(v,1));x=_mm_max_epi32(x,_mm_shuffle_epi32(x,0x4e));x=_mm_max_epi32(x,_mm_shuffle_epi32(x,0xb1));return _mm_cvtsi128_si32(x);}
static i32 hsum(const i32*p){__m256i v=_mm256_load_si256((void*)p);__m128i x=_mm_add_epi32(_mm256_castsi256_si128(v),_mm256_extracti128_si256(v,1));x=_mm_add_epi32(x,_mm_shuffle_epi32(x,0x4e));x=_mm_add_epi32(x,_mm_shuffle_epi32(x,0xb1));return _mm_cvtsi128_si32(x);}
static void scratch(i32*nat){memcpy(nat,leafv,(size_t)B*L*4);for(u32 b=B-1;b>=1;b--)nat[owner[b]]=isum[b]?hsum(nat+b*L):hmax(nat+b*L);}

typedef struct {u64 *w0,*w1,*w2,*w3;} Bits;
static Bits bits(u32 n){Bits b={al(n/8+64),al(n/512+64),al(n/32768+64),al(n/2097152+64)};return b;}
static inline void bset(Bits*b,u32 i){u32 w=i>>6;u64 o=b->w0[w];b->w0[w]=o|1ull<<(i&63);if(!o){u32 x=w>>6;u64 p=b->w1[x];b->w1[x]=p|1ull<<(w&63);if(!p){u32 y=x>>6;u64 q=b->w2[y];b->w2[y]=q|1ull<<(x&63);if(!q)b->w3[0]|=1ull<<y;}}}
static inline int btop(Bits*b){if(!b->w3[0])return -1;u32 y=63-__builtin_clzll(b->w3[0]);u32 x=y<<6|(63-__builtin_clzll(b->w2[y]));u32 w=x<<6|(63-__builtin_clzll(b->w1[x]));return w<<6|(63-__builtin_clzll(b->w0[w]));}
static inline void bclr(Bits*b,u32 i){u32 w=i>>6;if(!(b->w0[w]&=~(1ull<<(i&63)))){u32 x=w>>6;if(!(b->w1[x]&=~(1ull<<(w&63)))){u32 y=x>>6;if(!(b->w2[y]&=~(1ull<<(x&63))))b->w3[0]&=~(1ull<<y);}}}

typedef struct Node{struct Node*parent,*first,*next;i32 nat;u8 sum,leaf,dirty;u32 hi,lo;}Node;
static Node*N; static Node**heap; static u32 hn;
static inline int before(Node*a,Node*b){return (((u64)a->hi<<32)|a->lo)>(((u64)b->hi<<32)|b->lo);}
static void hpush(Node*x){u32 i=hn++;while(i){u32 p=(i-1)/2;if(!before(x,heap[p]))break;heap[i]=heap[p];i=p;}heap[i]=x;}
static Node*hpop(void){Node*r=heap[0],*x=heap[--hn];u32 i=0;for(;;){u32 c=2*i+1;if(c>=hn)break;if(c+1<hn&&before(heap[c+1],heap[c]))c++;if(!before(heap[c],x))break;heap[i]=heap[c];i=c;}if(hn)heap[i]=x;return r;}
static void A_edit(u32 s,i32 v){Node*n=N+s;if(n->nat==v)return;n->nat=v;Node*p=n->parent;if(p&&!p->dirty){p->dirty=1;hpush(p);}}
static void A_run(void){while(hn){Node*n=hpop();n->dirty=0;i32 v=0;if(n->sum)for(Node*k=n->first;k;k=k->next)v+=k->nat;else for(Node*k=n->first;k;k=k->next)v=k->nat>v?k->nat:v;if(v!=n->nat){n->nat=v;Node*p=n->parent;if(p&&!p->dirty){p->dirty=1;hpush(p);}}}}

static i32 *natB,*need;static Bits bb;
static void Bn_edit(u32 s,i32 v){i32 d=v-natB[s];if(!d)return;natB[s]=v;u32 b=s/L;if(isum[b])need[b]+=d;bset(&bb,b);}
static void Bn_run(void){int b;while((b=btop(&bb))>=0){bclr(&bb,b);if(!b)continue;i32 v=isum[b]?need[b]:hmax(natB+b*L);u32 s=owner[b];i32 d=v-natB[s];if(!d)continue;natB[s]=v;u32 p=s/L;if(isum[p])need[p]+=d;bset(&bb,p);}}

static i32 *natC;static Bits bc;
static void C_edit(u32 s,i32 v){if(natC[s]==v)return;natC[s]=v;bset(&bc,s/L);}
static void C_run(void){int b;while((b=btop(&bc))>=0){bclr(&bc,b);int hi=btop(&bc);while(b){i32 v=isum[b]?hsum(natC+b*L):hmax(natC+b*L);u32 s=owner[b];if(natC[s]==v)break;natC[s]=v;b=s/L;if(b<=hi){if(b<hi)bset(&bc,b);break;}}}}

static i32 *natD,*rel;static Bits bd;
static void D_edit(u32 s,i32 v){if(natD[s]==v)return;natD[s]=v;bset(&bd,s/L);}
static void D_run(void){int b;while((b=btop(&bd))>=0){bclr(&bd,b);int hi=btop(&bd);while(b){i32 v=isum[b]?hsum(natD+b*L):hmax(natD+b*L);u32 s=owner[b];i32 d=v-natD[s];if(!d)break;
 if(hi<0){i32 x=s,e;natD[x]+=d;for(;;){e=x;if(__builtin_add_overflow(x,rel[x],&x)||x<0)break;natD[x]+=d;}b=e/L;continue;}
 natD[s]=v;b=s/L;if(b<=hi){if(b<hi)bset(&bd,b);break;}}}}

typedef struct{i32 content,size,least,most;u32 parent;u8 line,stale;uint16_t pad;u32 first,next;}Box;static Box*E;static Bits be;static i32*natE;
static inline i32 heldE(Box*b){i32 v=b->content<b->most?b->content:b->most;return v>b->least?v:b->least;}
static inline int tell(u32 p,i32 was,i32 now){Box*b=E+p;if(b->line){b->content+=now-was;return 1;}if(now>=b->content){if(now==b->content)return b->stale;b->content=now;b->stale=0;return 1;}if(was==b->content){b->stale=1;return 1;}return b->stale;}
static void rescan(Box*b){i32 m=0;for(u32 k=b->first;k!=~0u;k=E[k].next)m=E[k].size>m?E[k].size:m;b->content=m;b->stale=0;}
static void E_edit(u32 s,i32 v){Box*b=E+s;b->content=v;i32 w=b->size,h=heldE(b);if(h==w)return;b->size=h;if(b->parent!=~0u&&tell(b->parent,w,h))bset(&be,b->parent);}
static void E_run(void){int i;while((i=btop(&be))>=0){bclr(&be,i);int hi=btop(&be);u32 s=i;for(;;){Box*b=E+s;if(b->stale)rescan(b);i32 w=b->size,h=heldE(b);if(h==w)break;b->size=h;u32 p=b->parent;if(p==~0u||!tell(p,w,h))break;if((int)p<=hi){if((int)p<hi)bset(&be,p);break;}s=p;}}}
typedef int64_t i64;static i64*gc;static i32*gl,*gm,*told,*hop;static u32*gp,*gn,*gf;static u8*gk;static Bits bg;static int gtop=-1;static i32*natG;
static inline i32 G_size(u32 s){i64 c=gc[s];c=c>gl[s]?c:gl[s];return c<gm[s]?c:gm[s];}
static inline void G_mark(u32 s,i32 old){if(gtop<0){gtop=s;told[s]=old;return;}if((int)s==gtop)return;u32 w=s>>6;if(bg.w0[w]>>(s&63)&1)return;told[s]=old;if((int)s>gtop){bset(&bg,gtop);gtop=s;}else bset(&bg,s);}
static void G_edit(u32 s,i32 v){if(gc[s]==v)return;i32 o=G_size(s);gc[s]=v;G_mark(s,o);}
static i64 G_scan(u32 p,i64 old){i64 m=0;for(u32 k=gf[p];k;k=gn[k]){i32 z=G_size(k);if(z==old)return old;m=z>m?z:m;}return m;}
static void G_run(void){while(gtop>=0){u32 s=gtop;gtop=btop(&bg);if(gtop>=0)bclr(&bg,gtop);i32 was=told[s];
 for(;;){i32 now=G_size(s);i64 d=now-was;if(!d)break;
  if(gtop<0){i64 x=s;while((x+=hop[x])>=0&&0);x=s;i64 e;for(;;){e=x+hop[x];if(e<0)break;gc[e]+=d;x=e;}if(x!=s){s=x;now=G_size(s);was=now-d;if(!gp[s]&&!s)break;}}
  if(!s)break;u32 p=gp[s];i32 w=G_size(p);if(gk[p])gc[p]+=d;else if(now>=gc[p]){if(now==gc[p])break;gc[p]=now;}else if(was==gc[p])gc[p]=G_scan(p,was);else break;
  if((int)p<=gtop){if((int)p<gtop&&p!=0)G_mark(p,w);else if((int)p<gtop)G_mark(p,w);break;}s=p;was=w;}}}
static void tree(u32 n,int deep){B=n/L;owner=al(B*4);isleaf=al(B*L);isum=al(B);leafv=al(B*L*4);memset(isleaf,1,B*L);u32 nextslot=0;isum[0]=1;for(u32 b=1;b<B;b++){u32 s=deep?(b-1)*L+rnd()%L:nextslot++;owner[b]=s;isleaf[s]=0;isum[b]=deep==2?1:!isum[s/L];}
 for(u32 s=0;s<B*L;s++)leafv[s]=isleaf[s]?64+rnd()%4096:0;}
static void test(const char*name,void(*edit)(u32,i32),void(*run)(void),i32*nat,u32 k,u32 rounds,int grow){
 u64 best[4]={~0ull,~0ull,~0ull,~0ull};u32*s=malloc(k*4);i32*v=malloc(k*4);
 for(u32 r=0;r<rounds;r++){for(u32 i=0;i<k;i++){do s[i]=(B*L-1)-rnd()%(k==1?(B*L+7)/8:B*L);while(!isleaf[s[i]]);v[i]=grow?100000+r+(i32)(rnd()%9000):64+rnd()%4096;leafv[s[i]]=v[i];}
  u64 c[4];count_start();for(u32 i=0;i<k;i++)edit(s[i],v[i]);run();count_stop(c);static u64 all[4];if(!r)memset(all,0,sizeof all);for(int j=0;j<4;j++){all[j]+=c[j];if(r==rounds-1)best[j]=all[j]/rounds;}}
 if(name[0]=='E'){for(u32 s=0;s<B*L;s++)natE[s]=E[s].size;}if(name[0]=='G'){for(u32 s=0;s<B*L;s++)natG[s]=s<L&&s?natB[s]:G_size(s);}if(name[0]!='A'){i32*w=al((size_t)B*L*4);scratch(w);if(memcmp(w,nat,(size_t)B*L*4)){printf("WRONG %s\n",name);exit(1);}free(w);}
 printf("  %-26s %10lu instr %10lu cyc %8lu L1m %7lu cm\n",name,best[0],best[1],best[2],best[3]);free(s);free(v);}
int main(int c,char**a){if(!count_open())return 1;u32 n=atoi(a[1]);int deep=atoi(a[2]);tree(n,deep);size_t m=(size_t)B*L*4;
 natB=al(m);natC=al(m);natD=al(m);natE=al(m);need=al(B*4);rel=al(m);scratch(natB);memcpy(natC,natB,m);memcpy(natD,natB,m);for(u32 b=0;b<B;b++)need[b]=hsum(natB+b*L);
 for(u32 s=0;s<B*L;s++)rel[s]=(s/L&&isum[s/L])?(i32)owner[s/L]-(i32)s:INT32_MIN;
 N=al((size_t)B*L*sizeof(Node));heap=al((size_t)B*8+64);for(u32 s=0;s<B*L;s++){N[s].nat=natB[s];N[s].leaf=isleaf[s];N[s].next=s%L<L-1?N+s+1:0;N[s].parent=s/L?N+owner[s/L]:0;N[s].hi=s>>16;N[s].lo=s<<8;}for(u32 b=1;b<B;b++){N[owner[b]].first=N+b*L;N[owner[b]].sum=isum[b];}
 E=al((size_t)B*L*sizeof(Box));for(u32 s=0;s<B*L;s++){E[s].size=E[s].content=natB[s];E[s].most=0x3fffffff;E[s].parent=s/L?owner[s/L]:~0u;E[s].first=~0u;E[s].next=s%L<L-1?s+1:~0u;}for(u32 b=1;b<B;b++){E[owner[b]].first=b*L;E[owner[b]].line=isum[b];}
 gc=al(2*m+64);gl=al(m);gm=al(m);told=al(m);hop=al(m);gp=al(m);gn=al(m);gf=al(m);gk=al(B*L);natG=al(m);bg=bits(B*L);
 for(u32 s=0;s<B*L;s++){gc[s]=natB[s];gm[s]=0x3fffffff;gp[s]=s/L?owner[s/L]:0;gn[s]=s%L<L-1?s+1:0;}for(u32 b=1;b<B;b++){gf[owner[b]]=b*L;gk[owner[b]]=isum[b];}
 for(u32 s=0;s<B*L;s++)hop[s]=s>=L&&gk[gp[s]]?(i32)gp[s]-(i32)s:INT32_MIN;
 bb=bits(B);be=bits(B*L);bc=bits(B);bd=bits(B);
 u32 one=1,pc=B*L/100?B*L/100:1;
 for(int t=0;t<2;t++){u32 k=t?pc:one;printf("%u boxes %s, %u leaves changed\n",n,deep==0?"wide":deep==1?"deep mixed":"deep sums",k);u32 r=t?5:deep&&n>100000?50:500;u64 keep=rs;i32*lv=al(m);
  memcpy(lv,leafv,m);
#define RUN(nm,e,q,x) rs=keep;memcpy(leafv,lv,m);test(nm,e,q,x,k,r,k==1);
  RUN("A heap, labels, pointers",A_edit,A_run,0)RUN("B bitset, stored sum",Bn_edit,Bn_run,natB)RUN("C bitset, chain, no sum",C_edit,C_run,natC)RUN("D as C, relative links",D_edit,D_run,natD)RUN("E one id a box, deltas",E_edit,E_run,natE)RUN("G content only, told",G_edit,G_run,natG)free(lv);}
}
