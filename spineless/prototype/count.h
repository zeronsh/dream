#pragma once
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <string.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static int fds[4]; static uint64_t ids[4];
static const char *names[4]={"instructions","cycles","L1d misses","cache misses"};
static int open_one(uint32_t type,uint64_t cfg,int group){struct perf_event_attr a;memset(&a,0,sizeof a);a.size=sizeof a;a.type=type;a.config=cfg;a.exclude_kernel=1;a.exclude_hv=1;a.disabled=group<0;a.read_format=PERF_FORMAT_GROUP;return syscall(SYS_perf_event_open,&a,0,-1,group,0);}
static int count_open(void){
 fds[0]=open_one(PERF_TYPE_HARDWARE,PERF_COUNT_HW_INSTRUCTIONS,-1); if(fds[0]<0){perror("perf");return 0;}
 fds[1]=open_one(PERF_TYPE_HARDWARE,PERF_COUNT_HW_CPU_CYCLES,fds[0]);
 fds[2]=open_one(PERF_TYPE_HW_CACHE,PERF_COUNT_HW_CACHE_L1D|(PERF_COUNT_HW_CACHE_OP_READ<<8)|(PERF_COUNT_HW_CACHE_RESULT_MISS<<16),fds[0]);
 fds[3]=open_one(PERF_TYPE_HARDWARE,PERF_COUNT_HW_CACHE_MISSES,fds[0]); return 1;}
static inline void count_start(void){ioctl(fds[0],PERF_EVENT_IOC_RESET,PERF_IOC_FLAG_GROUP);ioctl(fds[0],PERF_EVENT_IOC_ENABLE,PERF_IOC_FLAG_GROUP);}
static inline void count_stop(uint64_t v[4]){uint64_t b[8]={0};ioctl(fds[0],PERF_EVENT_IOC_DISABLE,PERF_IOC_FLAG_GROUP);if(read(fds[0],b,sizeof b)<0)perror("read");for(int i=0;i<4;i++)v[i]=(uint64_t)i<b[0]?b[1+i]:0;}
