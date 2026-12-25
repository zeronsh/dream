#include "marked.h"
#include <assert.h>
#include <stdio.h>
int main(void){
    Marked m=doubled((Marked){1.5f,6,-200}); assert(sizeof m==8 && m.by==3 && m.kind==7 && m.level==-100);
    Leveled l=lower((Leveled){0.5,-500},300); assert(sizeof l==16 && l.by==1.5 && l.level==-800);
    Named n={.double_=true,.at=9,.marked={0,1,-7}}; assert(at_of(n)==-63); n.double_=false; assert(at_of(n)==0);
    puts("ok"); return 0;
}
