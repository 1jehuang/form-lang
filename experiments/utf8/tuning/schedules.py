# /// script
# dependencies = ["numpy", "pyopencl"]
# ///
"""GPU list scheduling of the actual dense classifier. Run inside .lake/utf8/tuning."""
import os
import re
from pathlib import Path
import subprocess
import numpy as np
import pyopencl as cl

# Respect register anti-dependencies as well as true dependencies. Scores
# are only a ranking heuristic. The CPU and correctness harness decide.
src = Path('current.s').read_text()
head, rest = src.split('blocks:\n')
loop, tail = rest.split('vptest ymm15,ymm15\n')
lines = loop.strip().splitlines()
assert len(lines) == 72, 'requires GFNI and four blocks'
blocks = [lines[i:i+18] for i in range(0,72,18)]
reads, writes, masks = [], [], []
for i, line in enumerate(blocks[0]):
    dst, *args = re.findall(r'ymm\d+', line)
    reads.append(set(args))
    writes.append(dst)
    masks.append(sum(1<<j for j in range(i) if writes[j] in args or dst in reads[j] or dst == writes[j]))
source = '''
__kernel void rank_orders(__global uint *deps, __global uchar *orders, __global int *cost) {
    uint id=get_global_id(0), seed=id+1, done=0;
    int time[18]={0}, port[3]={0}, finish=0;
    for(int k=0;k<18;k++) {
        int choice=0; uint best=0;
        for(int i=0;i<18;i++) {
            if ((done & (1u<<i)) || (deps[i] & ~done)) continue;
            seed ^= seed<<13; seed ^= seed>>17; seed ^= seed<<5;
            if(seed>best) {best=seed; choice=i;}
        }
        int p=choice<4 ? 0 : (choice>=5 && choice<=9 ? 1 : 2);
        int start=max(port[p],k/5);
        for(int j=0;j<choice;j++) if(deps[choice] & (1u<<j)) start=max(start,time[j]);
        time[choice]=start+(choice<4 ? 4 : (p==1 ? 2 : 1));
        port[p]=start+1; finish=max(finish,time[choice]);
        done |= 1u<<choice; orders[id*18+k]=choice;
    }
    cost[id]=finish;
}
'''
dev = next(d for p in cl.get_platforms() for d in p.get_devices() if d.type & cl.device_type.GPU)
ctx = cl.Context([dev]); queue = cl.CommandQueue(ctx); mf=cl.mem_flags
program = cl.Program(ctx,source).build()
n = 1<<18
orders = np.empty((n,18), np.uint8); costs = np.empty(n,np.int32)
deps = cl.Buffer(ctx,mf.READ_ONLY | mf.COPY_HOST_PTR,hostbuf=np.array(masks,np.uint32))
out = cl.Buffer(ctx,mf.WRITE_ONLY,orders.nbytes); score=cl.Buffer(ctx,mf.WRITE_ONLY,costs.nbytes)
program.rank_orders(queue,(n,),None,deps,out,score)
cl.enqueue_copy(queue,orders,out); cl.enqueue_copy(queue,costs,score)
print(dev.name,n,'samples',len(np.unique(orders,axis=0)),'unique')
seen=set()
for i in np.argsort(costs,kind='stable'):
    order=tuple(map(int,orders[i]))
    if order in seen: continue
    assert sorted(order)==list(range(18))
    for k,x in enumerate(order): assert not masks[x] & ~sum(1<<j for j in order[:k])
    seen.add(order)
    new=''.join(b[j]+'\n' for b in blocks for j in order)
    Path('scheduled.s').write_text(head+'blocks:\n'+new+'vptest ymm15,ymm15\n'+tail)
    subprocess.run(['g++','scheduled.s','cmp.o','control.o','single.o','simdutf.o','-o','scheduled'],check=True)
    run=subprocess.check_output(['taskset','-c',os.getenv('CPU','3'),'./scheduled','quick'],text=True)
    print(*order,'score',costs[i],*(l.split()[-1] for l in run.splitlines()[1:]),flush=True)
    if len(seen)==24: break
