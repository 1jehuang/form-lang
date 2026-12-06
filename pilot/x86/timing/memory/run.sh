#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
out=${1:?supply a fresh results directory}; mkdir "$out"
cc -std=c11 -O2 -Wall -Wextra -Werror chase.c -o "$out/chase"
controls() {
 date -u; uname -srmo; cc --version; grep -m1 'model name' /proc/cpuinfo; cat /proc/loadavg
 for f in /sys/devices/system/cpu/cpu12/cache/index*/{type,level,size,shared_cpu_list,coherency_line_size} /sys/devices/system/cpu/cpu12/cpufreq/{related_cpus,scaling_driver,scaling_governor,scaling_min_freq,scaling_max_freq,scaling_cur_freq,energy_performance_preference} /sys/devices/system/cpu/intel_pstate/no_turbo /sys/kernel/mm/transparent_hugepage/enabled; do if test -r "$f"; then printf '%s: ' "$f"; cat "$f"; fi; done
}
controls > "$out/before.txt"
taskset -c 12 "$out/chase" > "$out/raw.csv"
controls > "$out/after.txt"
objdump -d --disassemble=chase "$out/chase" > "$out/loop.txt"
rm "$out/chase"
