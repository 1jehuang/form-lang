#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include <sched.h>
extern uint64_t form_fixed_sum(const uint64_t*),form_aligned_sum(const uint64_t*);
static uint64_t (*volatile fn[2])(const uint64_t*)={form_fixed_sum,form_aligned_sum};
static _Alignas(64) uint64_t x[520];
static uint64_t ns(void){struct timespec t; if(clock_gettime(CLOCK_MONOTONIC_RAW,&t))abort();return t.tv_sec*1000000000ull+t.tv_nsec;}
int main(void){
  if(sched_getcpu()!=0)return 2;
  uint64_t z=12345; for(int i=0;i<520;i++){z^=z<<13;z^=z>>7;z^=z<<17;x[i]=z;}
  for(int o=0;o<4;o++){uint64_t sum=0;for(int j=0;j<512;j++)sum+=x[o+j];for(int k=0;k<2;k++)if(fn[k](x+o)!=sum)return 3;}
  uint64_t start=ns();while(ns()-start<500000000)for(int i=0;i<8192;i++)fn[i%2](x);
  puts("round,offset,variant,ps");for(int r=0;r<24;r++)for(int j=0;j<4;j++)for(int h=0;h<2;h++){
    int o=(j+r)%4,k=(h+r)%2;start=ns();for(int i=0;i<16384;i++)fn[k](x+o);
    uint64_t dt=ns()-start;printf("%d,%d,%c,%llu\n",r,8*o,'a'+k,(unsigned long long)((dt*1000+8192)/16384));}
}
