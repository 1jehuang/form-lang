"""Static prior, not hardware evidence. Simulate the register-add region only."""
import json
import re
import subprocess as sp
from model import HELD_OUT


def simulate(chains):
    body='\n'.join(f'vpaddq %ymm15, %ymm{i%chains}, %ymm{i%chains}' for i in range(120))
    sim=sp.check_output(['llvm-mca','-mtriple=x86_64','-mcpu=pantherlake','-iterations=100'],input=body,text=True,stderr=sp.STDOUT)
    def stat(name): return int(re.search(rf'^{name}:\s+(\d+)\s*$',sim,re.M)[1])
    return stat('Total Cycles')/stat('Instructions')

if __name__=='__main__':
    print(json.dumps(dict(tool=sp.check_output(['llvm-mca','--version'],text=True).splitlines()[1].strip(),cpu_model='pantherlake',unit='simulated_cycles_per_vector_add', predictions={n:simulate(n) for n in (1,*HELD_OUT,15)}),indent=2))
