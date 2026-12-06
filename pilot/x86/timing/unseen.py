"""Reverse each full group of eight independent memory adds in both leaves."""
from pathlib import Path
here=Path(__file__).resolve().parent
print('.intel_syntax noprefix')
for name in ('fixed','peeled'):
    lines=(here.parent/'race'/f'form-{name}.inc').read_text().splitlines()
    i=0
    while i<len(lines):
        if all(i+j<len(lines) and lines[i+j].startswith(f'vpaddq ymm{j}, ymm{j}, ymmword') for j in range(8)):
            print('\n'.join(reversed(lines[i:i+8]))); i+=8
        else: print(lines[i]); i+=1
print('.section .note.GNU-stack,"",@progbits')
