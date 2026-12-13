"""Offline regression on private snapshots. Never execute the ELF."""
from pathlib import Path
import re
import struct
import subprocess
import sys


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def output(*cmd):
    return subprocess.check_output(cmd, text=True)


def gate(path, predict=False, reject=False):
    cmd = [sys.executable, 'scripts/kpages/check.py', path]
    result = subprocess.run(cmd + (['--predict'] if predict else []), capture_output=True, text=True)
    require(result.returncode == int(reject), (cmd, result.stdout, result.stderr))
    if reject and not predict:
        require('FAIL: unrecognized ELF envelope' in result.stderr, result.stderr)


def disasm(path, start, stop):
    text = output('objdump', '-d', '-m', 'i386:x86-64', '-Mintel', '--no-show-raw-insn',
                  f'--start-address={start}', f'--stop-address={stop}', path)
    return [' '.join(line.split('<')[0].split()) for line in
            re.findall(r'^\s*[0-9a-f]+:\s+(.+)$', text, re.M)]


def verify(path, raw, manifest):
    symbols = {name: int(addr, 16) for addr, _, name in
               (line.split() for line in output('nm', '-n', path).splitlines())}
    jobs, funcs = {}, {}
    for line in manifest.splitlines():
        if line.startswith('BASE '):
            base, cur = map(int, line.split()[1:])
        elif line.startswith('JOB '):
            i, token, data, saved, row, record, gas = map(int, line.split()[1:])
            jobs[i] = token, data, saved, row, record
            suffix = 'AB'[i]
            require((symbols['job'+suffix], symbols['data'+suffix], symbols[f'reservation{i}'])
                    == (token, data, saved), line)
            # First three PT_LOADs have VA = PA = file offset + 0xff000.
            require(struct.unpack_from('<Q', raw, token + 24 - 0xff000)[0] == data, 'job.data')
            require(struct.unpack_from('<Q', raw, data + 16 - 0xff000)[0] == gas, 'gas word')
        elif line.startswith('FN '):
            i, op, off = map(int, line.split()[1:])
            name = f"kadmission_{i}_0_{('reserve','dispatch','finish')[op]}"
            require(symbols[name] == off + 0xff000, name)
            funcs[i, op] = off
    require((symbols['SERVICE'], symbols['ACCOUNT'], symbols['CURRENT_WORD'], symbols['ROW0'],
             symbols['form_reset']) == (1, base, cur, jobs[0][3], 0x100cb0), 'quota symbols')
    start, end = symbols['start_service'], symbols['end_service']
    require(disasm(path, 0x100116, 0x10011b) == [f'call {start:x}'], 'boot call')
    require(disasm(path, 0x1002fd, 0x100307) ==
            ['test rdx,rdx', 'jne 100310', f'call {end:x}'], 'retirement branch')
    fail = f"jne {symbols['failed']:x}"
    head = ['sub rsp,0x8', f'mov edi,{jobs[0][3]//8:#x}', 'mov esi,0xe', 'call 100cb0']
    tail = ['sub rsp,0x8', 'mov rdi,QWORD PTR [rbx+0x18]', 'shr rdi,0x3', 'mov esi,0x400',
            'call 100cb0', 'mov rdi,QWORD PTR [rbx+0x18]', 'mov ecx,0x400', 'xor eax,eax',
            'repz scas rax,QWORD PTR [rdi]', fail]
    for i in (0, 1):
        token, data, saved, row, record = jobs[i]
        def call(op, stale=False):
            return ['xor edi,edi', f'mov rsi,QWORD PTR ds:{saved:#x}', f'mov edx,{base:#x}',
                    f'call {funcs[i, op]+0xff000:x}', 'test rax,rax' if stale else 'cmp rax,0x1', fail]
        select = f'mov QWORD PTR ds:{cur:#x},{record:#x}'
        head += [select, f'mov QWORD PTR ds:{row:#x},0x101', f'mov rax,QWORD PTR ds:{data+16:#x}',
                 'cmp rax,0x100', f"ja {symbols['failed']:x}", 'inc rax',
                 f'mov QWORD PTR ds:{saved:#x},rax'] + call(0) + call(1)
        tail += [f'cmp rbx,{token:#x}', fail if i else 'jne 1005b7', select] + call(2)
        for k, val in enumerate((0, 1, 0), 1):
            tail += [f'cmp QWORD PTR ds:{row+8*k:#x},{val:#x}', fail]
        tail += call(0, stale=True)
        if not i:
            tail += ['jmp 100638']
    for lo, hi, expected in [(start, end, head), (end, 0x10063d, tail)]:
        actual = disasm(path, lo, hi)
        for got, want in zip(actual, expected + ['add rsp,0x8', 'ret'], strict=True):
            require(got == want, (hex(lo), got, want))
    print('PASS: linked symbols, physical addresses, guards, calls and readbacks')
    return list(funcs.values()) + [0x1cb0]


def main(out, src):
    path = out / 'snapshot.elf'
    raw = src.read_bytes()
    path.write_bytes(raw)
    gate(path)
    report = output('lean', '--run', 'scripts/kbootquota/Check.lean', path)
    print(report, end='')
    offsets = verify(path, raw, report)
    for off in offsets:
        mutant = bytearray(raw)
        mutant[off] ^= 1
        r = subprocess.run(['.lake/build/bin/formcheck'], input=mutant, capture_output=True)
        require(r.returncode == 1 and b'paired dispatcher initialization or executable bytes' in r.stderr,
                ('linked body', hex(off)))
    # Entry, retirement condition, row count, identity, cap, gas load, bound,
    # increment, reservation, dispatch, scrub, finish, readback, stale probe.
    sites = [0x1117, 0x1300, 0x1417, 0x1428, 0x1434, 0x143c, 0x1442, 0x144e,
             0x1453, 0x1485, 0x1518, 0x155a, 0x157f, 0x162b]
    for off in sites:
        mutant = bytearray(raw)
        mutant[off] ^= 1
        path.write_bytes(mutant)
        gate(path, reject=True)
    # The stock ELF has sentinel inputs. Exercise masked words independently
    # of the pin, varying gas separately from the code count.
    for a, b in [(0, 256), (256, 0), (257, 0), (0, 257), (0, 2**64-1)]:
        image = bytearray(raw)
        for p, gas in [(0x8000, a), (0x12000, b)]:
            struct.pack_into('<QQQ', image, p, 0, 0, gas)
        path.write_bytes(image)
        gate(path, predict=True, reject=max(a,b) > 256)
    print('PASS: 7 linked body and 14 wrapper mutants rejected, 5 gas bounds cases')


if __name__ == '__main__':
    main(*map(Path, sys.argv[1:]))
