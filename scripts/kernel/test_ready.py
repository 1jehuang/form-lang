#!/usr/bin/env python3
"""Check the linked SysV symbol on Linux x86-64, including the entire GP page."""
import ctypes as c
import hashlib
import mmap
import os
from pathlib import Path
import subprocess
import sys

GP = 0x600000
CUR = 60
U64 = c.c_uint64
Page = U64 * 512
# SHA256 of KReady.X64.expected, the kernel-checked .text (including RET).
TEXT = "e82831725b5056842b5d9293a33439e28e8e33a61e67676dc569e898d1e6af17"


def linked(obj):
    with os.fdopen(os.memfd_create("form_ready.so"), "wb") as so:
        path = f"/proc/self/fd/{so.fileno()}"
        subprocess.run(["ld", "-shared", "-o", path, Path(obj).resolve()],
                       pass_fds=(so.fileno(),), check=True)
        ready = c.CDLL(path).form_ready
    ready.argtypes = [U64, U64]
    ready.restype = U64
    if hashlib.sha256(c.string_at(ready, 175)).hexdigest() != TEXT:
        raise AssertionError("linked form_ready differs from the proved text")
    return ready


def exercise(ready, actual, n):
    records = [64 + 4*j for j in range(n)]
    d = 4*n
    expected = Page()
    c.memset(expected, 0xa5, c.sizeof(Page))
    for j, p in enumerate(records):
        expected[p+3] = records[(j+1) % n]
    c.memmove(actual, expected, c.sizeof(Page))
    for mask in range(1 << n):
        for j, p in enumerate(records):
            value = (1, 1 << 63, 2**64 - 1)[j % 3] if mask & (1 << j) else 0
            actual[p+d] = expected[p+d] = value
        for i, p in enumerate(records):
            # First set bit strictly above i, wrapping to the lowest if needed.
            candidates = (mask & ~((1 << (i+1)) - 1)) or mask
            j = (candidates & -candidates).bit_length() - 1 if mask else i
            actual[CUR] = p
            expected[CUR] = records[j]
            found = ready(n, d)
            if found != bool(mask) or bytes(actual) != bytes(expected):
                raise AssertionError((n, mask, i, found, actual[CUR], expected[CUR]))
    return n * (1 << n)


def main(obj):
    ready = linked(obj)
    libc = c.CDLL(None)
    libc.mmap.restype = c.c_void_p
    # Address hint only. Never clobber an existing mapping with MAP_FIXED.
    addr = libc.mmap(c.c_void_p(GP), c.sizeof(Page), mmap.PROT_READ | mmap.PROT_WRITE,
                     mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS, -1, 0)
    if addr != GP:
        raise RuntimeError("cannot map the GP page at 0x600000")
    try:
        calls = sum(exercise(ready, Page.from_address(addr), n) for n in (1, 3, 16))
    finally:
        libc.munmap(c.c_void_p(addr), c.sizeof(Page))
    print(f"form_ready: {calls} native calls, all masks and cursors for N=1,3,16, full pages matched")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: test_ready.py READY.o")
    main(sys.argv[1])
