"""Offline schedule search over the emitted AVX2 reference, on a GFNI host."""
from pathlib import Path
import itertools, random, subprocess, os


def schedule(source, gf, loads, order, acc, u):
    head, tail = source.split('blocks:\n')
    body, end = tail.split('remain:\n')
    head = head.replace('cmp rsi,128\n', f'cmp rsi,{32*u}\n')
    line = body.split('vmovdqu ymm0, [rdi+32]')[0].splitlines()
    assert len(line) == 20 and line[19].startswith('vpor ymm15')
    head += 'vpbroadcastq ymm7, [rip+gf]\n'
    if acc: head += 'vpxor ymm6,ymm6,ymm6\n'
    if loads != 'direct':
        head += ('vpxor xmm5,xmm5,xmm5\nvpinsrd xmm5,xmm5,[rdi-4],3\n'
                 'vinserti128 ymm5,ymm5,xmm5,1\n')
    head += '.p2align 5\nblocks:\n'
    if gf & 1:
        line[4] = 'vgf2p8affineqb ymm4, ymm1, ymm7, 0'
        line[7] = ''
    if gf & 2:
        line[5] = 'vgf2p8affineqb ymm0, ymm0, ymm7, 0'
        line[8] = ''
    if loads != 'direct':
        line[0] += '\nvperm2i128 ymm5, ymm5, ymm0, 33'
        for i in range(1,4):
            if str(i) in loads: line[i]=f'vpalignr ymm{i}, ymm0, ymm5, {16-i}'
        line[3] += '\nvmovdqa ymm5, ymm0'
    # Three legal topological orders and two partial reductions.
    orders = [list(range(20)), [0,1,2,3,12,13,15,17,4,5,6,7,8,9,10,11,14,16,18,19],
              [0,1,2,3,4,6,7,9,10,14,5,8,11,16,12,13,15,17,18,19]]
    lines = '\n'.join(line[i] for i in orders[order])+'\n'
    hot = ''.join(lines.replace('rdi+0',f'rdi+{32*i}').replace('ymm15','ymm6' if acc and i%2 else 'ymm15') for i in range(u))
    hot += f'add rdi,{32*u}\nsub rsi,{32*u}\ncmp rsi,{32*u}\njae blocks\n'
    if acc: hot += 'vpor ymm15,ymm15,ymm6\n'
    return head+hot+'remain:\n'+end.replace('nibble: .byte','gf: .quad 0x1020408000000000\nnibble: .byte')


if __name__ == '__main__':
    ref = Path('before.s').read_text()
    variants = list(itertools.product(range(4),['direct','123','23','1'],range(3),range(2),[4]))
    random.Random(12).shuffle(variants)
    for variant in variants:
        Path('candidate.s').write_text(schedule(ref,*variant))
        subprocess.run(['g++','candidate.s','cmp.o','prior.o','single.o','simdutf.o','-o','candidate'],check=True)
        result = subprocess.check_output(['taskset','-c',os.getenv('CPU','3'),'./candidate','quick'],text=True)
        print(*variant,*(row.split()[-1] for row in result.splitlines()[1:]),flush=True)
