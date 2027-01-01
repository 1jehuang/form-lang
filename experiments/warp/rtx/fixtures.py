"""Local lab only. No fixture generator, expected results or CPU compiler on the worker."""

import os
import subprocess as sp
import tempfile
from collections import Counter
from functools import cache
from pathlib import Path
from struct import iter_unpack, pack, unpack_from

from link import RUST, digest, require, rust
from window import LIMIT, RECORD, WINDOWS

ORACLE = "480b15ba3492bd500c6ad283525261e52852831230f95ca9c91d81212342e3ce"
GUARD = b"\xa5" * 64


@cache
def palette():
    text = rust("examples/palette.rs").decode("ascii")
    return text[text.index("const fn color") :].split("\n}", 1)[0] + "\n}"


def program(w, slot):
    # Each post has a distinct symbol and salt, including neighboring tenants.
    fn = f"f{slot}"
    salt = slot * 17 + 13
    if w.name in ("wide", "medium") or slot % 4 == 0:
        return (
            palette()
            .replace("color(", fn + "(")
            .replace("let r = (index", f"let index = index ^ {salt}; let r = (index")
            .encode()
        )
    body = [
        "",
        f"i ^ {salt}",
        f"let x=(i ^ {salt})*17+7;(x&65535)<<16|x>>16",
        f"let a=i+{salt}; let a=(a&255)*a; (a>>8)^i",
    ][slot % 4]
    return f"const fn {fn}(i:u32)->u32{{{body}}}".encode()


def inputs(w):
    rows, messages = [], []
    cost = w.posts * w.width
    for t in range(w.tenants):
        owner, seq, credits, permission = 1000 + t, 37 * t + 5, cost * 3 + t, 1
        if w.stress:
            case = t % 32
            if case == 1:
                owner = 0
            if case == 2:
                credits = cost - 1
            if case == 3:
                seq = LIMIT - w.posts + 1
            if case == 4:
                seq = LIMIT - w.posts
            if case == 5:
                permission = 2
            if case == 6:
                credits = cost
        rows.append((owner, seq, credits, permission))
    for slot in range(w.slots):
        p, t = divmod(slot, w.tenants)
        owner, seq = rows[t][:2]
        seq = (seq + p) & LIMIT
        src = program(w, slot)
        port, fuel, quantum = 1, w.width, 256
        case = t % 32 if w.stress and p == 0 else -1
        if case == 8:
            owner = rows[t + 1][0]
        elif case == 9:
            seq -= 1
        elif case == 10:
            port = 2
        elif case == 12:
            fuel -= 1
        elif case == 13:
            quantum = 0
        elif case == 14:
            src = b"const fn nope(i:u32)->u32{missing}"
        elif case == 15:
            # Fail only on the last entry, after all preceding tiles succeeded.
            src = f"const fn late(i:u32)->u32{{{w.width - 2}-i}}".encode()
        elif case == 16:
            lets = "".join(f"let x{n}=i+{n};" for n in range(9))
            terms = "+".join(f"x{n}" for n in range(9))
            src = f"const fn pressure(i:u32)->u32{{{lets}{terms}}}".encode()
        elif case == 17:
            src = src.ljust(1024)
        elif case == 18:
            src = b"const fn bad(i:u32)->u32{i<<32}"
        elif case == 19:
            src = b""
        elif case == 20:
            fuel = LIMIT
        elif case == 21:
            seq, port = LIMIT, LIMIT
        require(len(src) <= 1024, "oversized fixture")
        length = LIMIT if case == 11 else len(src)
        messages.append(pack("<6I1024s", owner, seq, port, length, fuel, quantum, src))
    raw = b"".join(pack("<4I", *r) for r in rows) + b"".join(messages)
    require(len(raw) == w.inbox, "mailbox size")
    return raw


def reference(work):
    # Only original requests go to the independently implemented Rust oracle.
    # No device, network, home, repository, credential or candidate code.
    data = (RUST / "experiments/gpu/target/release/jr-gpu").read_bytes()
    require(digest(data) == ORACLE, "unexpected hosted-built reference")
    binary = work / "jr-gpu"
    binary.write_bytes(data)
    binary.chmod(0o500)
    # fmt: off
    return ["timeout", "15", "prlimit", "--cpu=12", "--as=4294967296", "--", "bwrap",
            "--die-with-parent", "--unshare-all", "--unshare-user", "--disable-userns", "--clearenv",
            "--new-session", "--as-pid-1", "--ro-bind", "/usr/lib", "/usr/lib", "--symlink",
            "usr/lib", "/lib", "--ro-bind", "/lib64", "/lib64", "--dev", "/dev", "--proc", "/proc",
            "--size", "8388608", "--tmpfs", "/tmp", "--chdir", "/tmp", "--ro-bind", binary,
            "/jr-gpu", "--remount-ro", "/", "--", "/jr-gpu", "warp-reference"]
    # fmt: on


def objects(command, width, records):
    stride = 2048 + 4 * width
    cap = min(1024, (1 << 20) // width)
    for i in range(0, len(records), cap):
        chunk = records[i : i + cap]
        data = sp.check_output(
            command, input=pack("<II", width, 4) + b"".join(chunk), timeout=20
        )
        require(len(data) == 8 + stride * len(chunk), "reference length")
        for j in range(8, len(data), stride):
            yield data[j : j + stride]


def expected(w, raw, command):
    # Independent serial model of immutable reservation and full-window replay.
    state = list(iter_unpack("<4I", raw[: 16 * w.tenants]))
    counts = Counter()
    result = bytearray()
    cost = w.width * w.posts
    for turn in range(w.turns):
        successor, rejected = [], []
        for row in state:
            owner, seq, credit, port = row
            reason = (
                12
                if seq + w.posts > LIMIT
                else 11
                if credit < cost
                else 10
                if not owner or port != 1
                else 0
            )
            rejected.append(reason)
            successor.append(
                row if reason else (owner, seq + w.posts, credit - cost, port)
            )
        result.extend(b"".join(pack("<4I", *r) for r in successor))
        records, errors = [], []
        for slot in range(w.slots):
            p, t = divmod(slot, w.tenants)
            offset = 16 * w.tenants + slot * RECORD
            owner, seq, _, policy = state[t]
            who, number, port, size, fuel, quantum = unpack_from("<6I", raw, offset)
            error = rejected[t]
            if not error:
                if size > 1024 or fuel != w.width or quantum != 256:
                    error = 9
                elif port != policy:
                    error = 8
                elif number != seq + p:
                    error = 7
                elif who != owner:
                    error = 6
                elif w.stress and not p:
                    error = {14: 1, 15: 4, 16: 2, 18: 4, 19: 1}.get(t % 32, 0)
            if w.stress and not turn and slot in (0, w.slots - 1):
                error = 13
            if not error:
                require(not turn, "replay accepted")
                records.append(raw[offset + 12 : offset + RECORD])
            errors.append(error)
            counts[str(error)] += 1
            result.extend(
                pack("<4I", owner, slot, error, 0 if error else w.stride - 128)
            )
        replies = iter(objects(command, w.width, records))
        for slot, error in enumerate(errors):
            damage = w.stress and not turn
            result.extend(bytes(4) + GUARD[4:] if damage and not slot else GUARD)
            result.extend(bytes(w.stride - 128) if error else next(replies))
            result.extend(
                GUARD[:-4] + bytes(4) if damage and slot == w.slots - 1 else GUARD
            )
        require(next(replies, None) is None, "unclaimed reference")
        state = successor
    require(len(result) == w.output, "wrong complete image size")
    return result, dict(counts)


def verify(command, w, raw, actual):
    want, counts = expected(w, raw, command)
    if actual != want:
        offset = next(
            (i for i, (a, b) in enumerate(zip(actual, want, strict=False)) if a != b),
            min(len(actual), len(want)),
        )
        raise ValueError(
            f"{w.name}: byte {offset} differs: {actual[offset : offset + 16].hex()} != {want[offset : offset + 16].hex()}"
        )
    return {"input": digest(raw), "output": digest(actual), "outcomes": counts}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=os.environ["JCODE_SCRATCH_DIR"]) as path:
        cmd = reference(Path(path))
        for window in WINDOWS:
            image, stats = expected(window, inputs(window), cmd)
            print(window.name, stats, len(image), digest(image), flush=True)
