#include "count.h"
int main(){if(!count_open())return 1;printf("fds %d %d %d %d\n",fds[0],fds[1],fds[2],fds[3]);uint64_t v[4];for(int k=0;k<3;k++){count_start();for(volatile int i=0;i<1000000;i++);count_stop(v);printf("%lu %lu %lu %lu\n",v[0],v[1],v[2],v[3]);}}
