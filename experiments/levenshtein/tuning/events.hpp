#pragma once
#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <sched.h>
#include <cpuid.h>
#include <cerrno>

// Intel perfmon PTL/events/pantherlake_cougarcove_core.json v1.13.
// Restrict raw events to the validated CPU model and core type. Each pass
// opens only four counters. Do not mix multiplexed or unavailable counts.
namespace pmu {
struct Event { const char* name; uint64_t config; };
constexpr Event groups[][4] = {
  {{"cycles",0}, {"instructions",1}, {"branches",4}, {"mispredicts",5}},
  {{"slots",0x01a4},{"backend",0x02a4},{"memory",0x10a4},{"bad_spec",0x04a4}},
  {{"l1_miss",0x08d1},{"l2_miss",0x10d1},{"icache_stall",0x0480},{"retired_slots",0x02c2}},
  {{"load_stall",0x050021a6},{"store_full",0x020040a6},{"stall",0x040004a3},{"cycles_raw",0x003c}},
  {{"load_uops",0x04b2},{"store_data_uops",0x10b2},{"alu_uops",0x02b2},{"shift_uops",0x20b2}},
  {{"frontend",0x019c},{"fetch_latency",0x049c},{"zero_ports",0x80a6},{"slots_fe",0x01a4}}
};

inline bool supported() {
  unsigned a,b,c,d;
  if (!__get_cpuid(1,&a,&b,&c,&d) || (a & 0x0fff0ff0) != 0x000c06c0) return false;
  return __get_cpuid(0x1a,&a,&b,&c,&d) && (a>>24)==0x40;
}

struct Counters {
  int fd[4] = {-1,-1,-1,-1};
  unsigned group;
  struct Count { uint64_t value, enabled, running; } first[4]{};
  explicit Counters(unsigned g):group(g) {
    if (g >= std::size(groups) || (g && !supported()))
      throw std::runtime_error("pin to an Intel 06_CC performance core for raw events");
    for (int i=0;i<4;++i) {
      perf_event_attr a{};
      a.size=sizeof a;
      a.type=g ? PERF_TYPE_RAW : PERF_TYPE_HARDWARE;
      a.config=groups[g][i].config;
      a.exclude_kernel=a.exclude_hv=1;
      a.read_format=PERF_FORMAT_TOTAL_TIME_ENABLED|PERF_FORMAT_TOTAL_TIME_RUNNING;
      fd[i]=syscall(SYS_perf_event_open,&a,0,-1,-1,PERF_FLAG_FD_CLOEXEC);
      if (fd[i]<0) throw std::runtime_error(std::string(groups[g][i].name)+": "+strerror(errno));
    }
  }
  Counters(const Counters&)=delete;
  ~Counters(){for(int f:fd) close(f);}
  Count sample(int i) {
    Count c{};
    if(read(fd[i],&c,sizeof c)!=sizeof c) throw std::runtime_error("PMU read failed");
    return c;
  }
  void start(){ for(int i=0;i<4;++i) first[i]=sample(i); }
  void report(int calls) {
    Count last[4];
    for(int i=0;i<4;++i) last[i]=sample(i);
    for(int i=0;i<4;++i) {
      auto enabled=last[i].enabled-first[i].enabled, running=last[i].running-first[i].running;
      if(!running || enabled!=running) throw std::runtime_error("PMU not scheduled continuously");
      std::cout << groups[group][i].name << '=' << double(last[i].value-first[i].value)/calls << ' ';
    }
    std::cout << std::endl;
  }
};
}
