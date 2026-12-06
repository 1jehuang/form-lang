/* Paired user-mode core cycles (not TSC). Compile with unseen.py assembly. */
#define _GNU_SOURCE
#include <linux/perf_event.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>
extern uint64_t form_fixed_sum(const uint64_t*),form_aligned_sum(const uint64_t*);
static uint64_t(*volatile fn[2])(const uint64_t*)={form_fixed_sum,form_aligned_sum};
static _Alignas(64) uint64_t x[520];
int main(int argc,char**argv){
 if(argc!=2)return 2;
 struct perf_event_attr a={.size=sizeof(a),.type=PERF_TYPE_HARDWARE,.config=strtoull(argv[1],NULL,10)<<32,.exclude_kernel=1,.exclude_hv=1,.disabled=1,.read_format=PERF_FORMAT_TOTAL_TIME_ENABLED|PERF_FORMAT_TOTAL_TIME_RUNNING};
 int fd=syscall(SYS_perf_event_open,&a,0,-1,-1,PERF_FLAG_FD_CLOEXEC);if(fd<0){perror("perf_event_open");return 1;}
 for(int i=0;i<520;i++)x[i]=i+1;
 for(int o=0;o<4;o++)for(int k=0;k<2;k++)if(fn[k](x+o)!=512ull*(513+2*o)/2)return 3;
 for(int i=0;i<2000000;i++)fn[i%2](x+(i%4));
 puts("cpu,round,offset,variant,cycles,calls,enabled_ns,running_ns");
 for(int r=0;r<15;r++)for(int j=0;j<4;j++)for(int h=0;h<2;h++){
 int k=(r+h)%2,o=(r+j)%4; uint64_t before[3],after[3];
 if(read(fd,before,sizeof(before))!=sizeof(before)||ioctl(fd,PERF_EVENT_IOC_ENABLE,0))return 4;
 for(int i=0;i<16384;i++)fn[k](x+o);
 if(ioctl(fd,PERF_EVENT_IOC_DISABLE,0)||read(fd,after,sizeof(after))!=sizeof(after))return 5;
 for(int i=0;i<3;i++)after[i]-=before[i];
 if(!after[0]||!after[1]||after[1]!=after[2])return 6;
 printf("%d,%d,%d,%c,%llu,16384,%llu,%llu\n",sched_getcpu(),r,o*8,'a'+k,(unsigned long long)after[0],(unsigned long long)after[1],(unsigned long long)after[2]);}
 return 0;}
