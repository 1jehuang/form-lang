"""Exercise emitted functions, not an x86 interpreter. Python sums never wrap."""
import ctypes as c
import sys

lib = c.CDLL(sys.argv[1])
u64 = c.c_uint64
MAX = 2**64 - 1
CUR = 60
WORDS = 720960
Arena = u64 * (WORDS + 2)
compare = c.CDLL(None).memcmp
compare.argtypes = [c.c_void_p, c.c_void_p, c.c_size_t]
compare.restype = c.c_int
arenas = [Arena(), Arena()]
expected = Arena()
counts = [0, 0]


def invoke(op, epoch, amount):
    # Compute Allowed and commit independently on the entire guarded image.
    ok = (expected[1 + CUR] == record and expected[p] == op and
          expected[p+1] == epoch < MAX and amount > 0 and
          amount + expected[peer+2] <= expected[row] and
          expected[p+2] == (amount if op else 0))
    if ok:
        expected[p:p+3] = [(op+1) % 3, epoch + (op == 2), 0 if op == 2 else amount]
    result = funcs[op](epoch, amount, c.byref(mem, 8))
    if result != int(ok) or compare(mem, expected, c.sizeof(mem)):
        diff = next((i-1 for i, x in enumerate(mem) if expected[i] != x), None)
        raise AssertionError((tenant, slot, op, epoch, amount, ok, result, diff))
    counts[int(ok)] += 1


for tenant in (0, 12345, 65535):
    record = 64 + 4*tenant
    row = 1 + 262208 + 7*tenant  # index includes left sentinel
    for slot in (0, 1):
        p, peer = row+1+3*slot, row+4-3*slot
        funcs = [getattr(lib, f'kadmission_{tenant}_{slot}_{op}')
                 for op in ('reserve', 'dispatch', 'finish')]
        for fn in funcs:
            fn.argtypes = [u64, u64, c.c_void_p]
            fn.restype = u64
        for i, mem in enumerate(arenas):
            c.memset(mem, 0xa5+i, c.sizeof(mem))
            mem[1+CUR] = record
            mem[row] = 10
            mem[peer:peer+3] = [1, 0, 4]
            mem[p:p+3] = [0, 8, 0]
            c.memmove(expected, mem, c.sizeof(mem))
            for op in range(3):
                invoke((op+1) % 3, 8, 6)  # wrong phase
                for caller in (record-4, record+4):
                    expected[1+CUR] = mem[1+CUR] = caller
                    invoke(op, 8, 6)
                expected[1+CUR] = mem[1+CUR] = record
                for epoch in (7, 9):
                    invoke(op, epoch, 6)
                for amount in ((0, 5, 7) if op else (0, 7, MAX)):
                    invoke(op, 8, amount)
                # Charge too small or too large, independent of quota.
                for charge in ((5, 7) if op else (7,)):
                    expected[p+2] = mem[p+2] = charge
                    invoke(op, 8, 6)
                expected[p+2] = mem[p+2] = 6 if op else 0
                expected[peer+2] = mem[peer+2] = MAX
                invoke(op, 8, 6)  # malformed peer exceeds capacity
                expected[peer+2] = mem[peer+2] = 4
                invoke(op, 8, 6)
                invoke(op, 8, 6)  # replay
            invoke(0, 8, 6)  # stale after finish
            expected[row] = mem[row] = MAX
            expected[p+1] = mem[p+1] = MAX-1
            invoke(0, MAX-1, MAX)  # mathematical sum exceeds uint64
            expected[peer:peer+3] = mem[peer:peer+3] = [0, 0, 0]
            for op in range(3):
                invoke(op, MAX-1, MAX)
            invoke(0, MAX, 1)  # permanently retired

if counts != [456, 72]:
    raise AssertionError(f'unexpected coverage: {counts}')
print(f'18 native symbols, 2 bases: {counts[1]} accepts, {counts[0]} rejects, full images matched')
