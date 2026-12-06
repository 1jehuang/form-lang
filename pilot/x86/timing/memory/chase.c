#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sched.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <time.h>
#include <unistd.h>

typedef struct node { struct node *next; char pad[56]; } Node;
_Static_assert(sizeof(Node)==64,"one line per node");
static uint64_t rnd(uint64_t *x) { *x ^= *x<<13; *x ^= *x>>7; return *x ^= *x<<17; }
static uint64_t now(void) { struct timespec t; if(clock_gettime(CLOCK_MONOTONIC_RAW,&t)) abort(); return (uint64_t)t.tv_sec*1000000000+t.tv_nsec; }
__attribute__((noinline,noclone)) static Node *chase(Node *p, size_t n) {
    while(n--) p=p->next;
    return p;
}
int main(void) {
    cpu_set_t cpus; CPU_ZERO(&cpus); CPU_SET(12,&cpus);
    if(sched_setaffinity(0,sizeof(cpus),&cpus) || sysconf(_SC_PAGESIZE)!=4096) abort();
    size_t kib[]={8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072};
    puts("repeat,bytes,seed,loads,elapsed_ns,ns_per_load,cpu_before,cpu_after,minflt,majflt,involuntary_switches");
    for(unsigned r=0;r<7;r++) for(unsigned j=0;j<14;j++) {
        size_t bytes=kib[(j*5+r*3)%14]*1024,n=bytes/64;
        uint64_t seed=UINT64_C(0x4f2a6193)+bytes+r, state=seed;
        Node *base=mmap(NULL,bytes,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        if(base==MAP_FAILED || madvise(base,bytes,MADV_NOHUGEPAGE)) abort();
        size_t *idx=malloc(n*sizeof(*idx)); if(!idx) abort();
        for(size_t i=0;i<n;i++) idx[i]=i;
        for(size_t i=n-1;i;i--) {size_t k=rnd(&state)%(i+1),v=idx[k];idx[k]=idx[i];idx[i]=v;}
        for(size_t i=0;i<n;i++) base[idx[i]].next=&base[idx[(i+1)%n]];
        free(idx);
        Node *p=chase(base,n); if(p!=base) abort();
        size_t loads=n>1048576?n:1048576;
        struct rusage a,b; int c=sched_getcpu(); getrusage(RUSAGE_THREAD,&a);
        uint64_t start=now(); p=chase(p,loads); __asm__ volatile("" : "+r"(p) :: "memory"); uint64_t dt=now()-start;
        getrusage(RUSAGE_THREAD,&b); int d=sched_getcpu(); if(p!=base || c!=12 || d!=12) abort();
        printf("%u,%zu,%llu,%zu,%llu,%.6f,%d,%d,%ld,%ld,%ld\n",r+1,bytes,(unsigned long long)seed,loads,(unsigned long long)dt,(double)dt/loads,c,d,b.ru_minflt-a.ru_minflt,b.ru_majflt-a.ru_majflt,b.ru_nivcsw-a.ru_nivcsw);
        munmap(base,bytes);
    }
}
