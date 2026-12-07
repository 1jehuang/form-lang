"""Fail closed on unfamiliar control flow. Works on raw or XZ traces."""
import lzma
import re
import sys
from pathlib import Path


def require(ok, explanation):
    if not ok:
        raise ValueError(explanation)


def read(path):
    return (lzma.open if path.suffix == '.xz' else open)(path, 'rt').readlines()


def count(lines):
    pattern = re.compile(r'Trace 0: 0x[0-9a-f]+ \[[0-9a-f]+/([0-9a-f]+)/[0-9a-f]+/[0-9a-f]+\]\s*')
    pcs = [int(m[1], 16) if (m := pattern.fullmatch(s)) else None for s in lines]
    call, ret = 0x1006ddc, 0x1006de0
    loop = pcs.index(0x10024cc)  # after checking first echo
    begin = pcs.index(call, pcs.index(0x1002488, loop))  # caller write
    end = max(i for i, pc in enumerate(pcs) if pc == ret)
    # The final return is to musl read, and the caller's successful path at
    # 0x10024ae is the debugger stop. Check the entire intervening suffix.
    require(pcs[end:] == [ret, 0x1007050, 0x1007052, 0x1007054, 0x1007058,
                           0x1002fc0, 0x1002fc2, 0x1002fc4, 0x1002fe4], 'read return suffix')
    prior = max(i for i, pc in enumerate(pcs[:begin]) if pc == 0x100268e)
    prior_call = pcs.index(call, prior)
    require(prior_call < begin and 'desc=user_ecall' in lines[prior_call+1]
            and 0x1002692 not in pcs[prior:begin], 'no outstanding responder read')
    markers = {call, ret, 0x1002692, 0x100269a, 0x10026ae, 0x100268e, 0x100248c, 0x10024aa}
    events = [pc for pc in pcs[begin:end] if pc in markers]
    # Allow either peer to run first, but require one completed send/read pair
    # on each side, an actual echoed byte load, and a successful caller read.
    require(events.count(0x1002692) == events.count(0x100269a) == events.count(0x10026ae) == 1,
            'missing responder read/load/echo')
    require(events.count(0x100248c) == events.count(0x10024aa) == 1, 'missing caller write/read')
    require(events.index(0x1002692) < events.index(0x100269a) < events.index(0x10026ae), 'echo order')
    faults = 0
    for i in range(begin, end):
        if pcs[i] is None:
            require(re.fullmatch(r'riscv_cpu_do_interrupt: hart:0, async:0, cause:0*8, epc:0x1006ddc, tval:0x0+, desc=user_ecall\s*', lines[i]) and pcs[i-1] == call, 'unexpected event: '+lines[i])
            faults += 1
        else:
            require(pcs[i] != pcs[i-1], 'ambiguous repeated dispatch')
    require(faults == events.count(call) == 3 + events.count(0x100268e), 'unexpected syscall count')
    dispatches = end - begin - faults
    print(f'byte=1 dispatches={dispatches} synchronous_ecalls={faults} retired={dispatches-faults}')


if __name__ == '__main__':
    trace, serial = map(Path, sys.argv[1:])
    log = read(serial)
    require('IPC_RESULT rounds=256 status=0\n' in log and
            'isolation: peer write faulted and owner byte unchanged\n' in log, 'guest validation')
    count(read(trace))
