#include "shapes.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
static int32_t twice(int32_t v){ return add(v, v); }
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
int main(int count,char**words){
    int rounds=count>1?atoi(words[1]):20;
    setenv("LAST_OF_ALL","some words",1);
    assert(variable("LAST_OF_ALL","/there/is/no/such/folder/there/is/no/such/folder/there/is/no/such/folder")==10);
    assert(add(2,3)==5 && time_goes_on(1000));
    Point a={0,2},b={4,8}; Point m=middle(a,&b); assert(m.x==2&&m.y==5);
#if !defined(__clang__) || !defined(__x86_64__)
    Row r={.all={1,2,3,4}}; r=turned(2,r); assert(r.all[0]==8&&r.all[1]==6&&r.all[2]==4&&r.all[3]==2);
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
    puts("ok"); return 0;
}
