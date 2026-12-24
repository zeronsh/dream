#include "shapes.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#ifdef _WIN32
#define setenv(name,value,anew) _putenv_s(name,value)
#endif
static int32_t twice(int32_t v){ return add(v, v); }
static void* visitor(void* a){ visit(); visit(); *(int64_t*)a=visit(); return 0; }
static void* work(void* a){
    long id=(long)a; uint8_t room[64];
    for(int i=0;i<3000;i++){
        char x[16]; snprintf(x,16,"t%ld",id);
        int n=concat(x,"abc",room,64); assert(n==(int)strlen(x)+4); assert(!strncmp((char*)room,x,strlen(x)));
        assert(apply(twice,5,1)==32);
        assert(time_goes_on(50));
        void*p=malloc(100+i); free(p);
    }
    return 0;
}
#ifdef __linux__
#include <unistd.h>
extern int __cxa_thread_atexit_impl(void (*)(void*), void*, void*);
extern void* __dso_handle;
static void late(void* a){ int64_t* seen=a; for(int i=0;i<3;i++) assert(visits_here()==100 && visit()==101); seen[1]++; }
static void* ends_late(void* a){ __cxa_thread_atexit_impl(late,a,&__dso_handle); assert(visits_here()==100); visit(); *(int64_t*)a=visit(); return 0; }
static long pages(void){ long n=0; FILE* f=fopen("/proc/self/statm","r"); assert(f && fscanf(f,"%ld",&n)==1); fclose(f); return n; }
static void calls_after_the_end_of_a_thread(void){
    int64_t seen[2]={0,0}; long before=0;
    for(int i=0;i<200;i++){
        pthread_t t; pthread_create(&t,0,ends_late,seen); pthread_join(t,0);
        assert(seen[0]==102 && seen[1]==i+1);
        if(i==20) before=pages();
    }
    assert(pages()-before<(4L<<30)/sysconf(_SC_PAGESIZE));
}
#else
static void calls_after_the_end_of_a_thread(void){}
#endif
int main(int count,char**words){
    int rounds=count>1?atoi(words[1]):20;
    setenv("LAST_OF_ALL","some words",1);
    assert(variable("LAST_OF_ALL","/there/is/no/such/folder/there/is/no/such/folder/there/is/no/such/folder")==10);
    assert(add(2,3)==5 && time_goes_on(1000));
    Point a={0,2},b={4,8}; Point m=middle(a,&b); assert(m.x==2&&m.y==5);
#if !defined(__clang__) || !defined(__x86_64__)
    Row r={.all={1,2,3,4}}; r=turned(2,r); assert(r.all[0]==8&&r.all[1]==6&&r.all[2]==4&&r.all[3]==2);
#endif
    assert(is_owed((Scaled){-7,0.5f},(Alone){-9}));
#if defined __riscv
    bool(*volatile of_registers)(uint64_t,float,uint64_t)=(void*)is_owed; assert(of_registers(0x5fffffff9,0.5f,0x3fffffff7));
#endif
    move_by(&m,1.5); assert(m.x==3.5&&m.y==6.5);
    assert(length("hello")==5);
    assert(next_color(Color_RED)==Color_GREEN && next_color(Color_GREEN)==Color_BLUE);
    Tight t={3,100,{1,2}}; assert(sizeof t==21); assert(sum(t)==106); widen(&t); assert(t.value==101&&t.at.x==2);
    Word w=as_word(0x0102); assert(w.bytes[0]==2&&w.bytes[1]==1);
    int32_t v[7]; fill(v,7,9); assert(v[6]==9);
    for(int round=0;round<rounds;round++){ pthread_t th[16];
    for(long i=0;i<16;i++) pthread_create(&th[i],0,work,(void*)i);
    for(long i=0;i<16;i++) pthread_join(th[i],0);}
    moves=10; last_row.all[1]=7; assert(count_a_move()==18 && moves==11 && (uintptr_t)&last_row%64==0);
    visit(); int64_t seen[4]; pthread_t v2[4];
    for(int i=0;i<4;i++) pthread_create(&v2[i],0,visitor,&seen[i]);
    for(int i=0;i<4;i++){ pthread_join(v2[i],0); assert(seen[i]==103); }
    assert(visit()==102);
    calls_after_the_end_of_a_thread();
    puts("ok"); return 0;
}
