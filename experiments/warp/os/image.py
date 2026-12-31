"""Lower installed Form OS machine sites, not model answers or call traces."""

import re
import struct
import subprocess
from hashlib import sha256
from pathlib import Path
from typing import NamedTuple

from entry import veneer

ROOT = Path(__file__).resolve().parents[3]
FILES = [
    "form-kernel",
    "form-kernel.host.work",
    "form-kernel.host.model",
    "form-kernel.elf",
    "form-kernel.work",
    "form-kernel.model",
    "form-fip",
    "form-fip.work",
    "form-fip.model",
]
KERNEL, USER = 0x10000C, 0x401000
MODULE, MBI = 0x400000, 0x8000
RAM = 128 << 20
PREFIXES = {
    # Fixed raw hardware profiles. Generated procedures come from the model.
    KERNEL: (0x1006CF, "9489e7e62fd22b6f1eec8d0f662a5633efe15e43f2298059653bc26608054357"),
    USER: (0x401057, "86d104dd0901fc66375a400c0396b868e8cbbb9b1c5a1b5bf81d7f11672c7468"),
}


def require(ok, text):
    if not ok:
        raise ValueError(text)


def digest(data):
    return sha256(data).hexdigest()


def snapshot(directory):
    # Same publisher trust boundary as form-os check. Never run an adapter (or
    # guest program) supplied by the caller. Keep only the bytes we checked.
    for name in ("form-os", *FILES):
        path = directory / name
        require(
            not path.is_symlink() and path.is_file() and 0 < path.stat().st_size <= 16 << 20,
            f"missing or indirect Form artifact: {name}",
        )
    meta = (directory / "form-os").read_text()
    stamps = re.findall(
        r"^readonly stamp=([0-9a-f]{64}) profile=([0-9a-f]{64}) sources=([0-9a-f]{64})$",
        meta,
        re.MULTILINE,
    )
    require(len(stamps) == 1, "missing or ambiguous Form OS publisher stamp")
    stamp, profile, recorded = stamps[0]
    stock = ROOT / "scripts/kernel/fip/FipProfile.form"
    require(profile == digest(stock.read_bytes()), "expected stock FIP profile")
    sources = (
        subprocess.check_output(
            ["bash", "scripts/kernel/fip/form-os.sh", "--sources"], cwd=ROOT, timeout=30
        )
        .decode()
        .strip()
    )
    require(recorded == sources, "stale Form OS: run scripts/kernel/build.sh form-kernel")
    data = {name: (directory / name).read_bytes() for name in FILES}
    seal = "".join(f"{digest(data[n])}  {n}\n" for n in FILES)
    require(digest(seal.encode()) == stamp, "mismatched Form OS image set")
    return data


def segments(elf, base):
    # Multiboot loads a 32-bit i386 ELF. The user image is an x86-64 ELF.
    kernel = base == KERNEL
    tag, machine = (1, 3) if kernel else (2, 62)
    require(len(elf) >= 64 and elf[:7] == b"\x7fELF" + bytes((tag, 1, 1)), "bad ELF class")
    require(struct.unpack_from("<HHI", elf, 16) == (2, machine, 1), "bad ELF machine")
    entry, off = struct.unpack_from("<II" if kernel else "<QQ", elf, 24)
    size, count = struct.unpack_from("<HH", elf, 42 if kernel else 54)
    require(
        entry == base
        and size == (32 if kernel else 56)
        and 0 < count <= 16
        and off + size * count <= len(elf),
        "bad ELF headers",
    )
    last = 0 if kernel else MODULE
    limit = MODULE if kernel else 1 << 47
    loads = []
    for i in range(count):
        if kernel:
            kind, file, va, pa, n, span, flags, _ = struct.unpack_from("<8I", elf, off + size * i)
        else:
            kind, flags, file, va, pa, n, span, _ = struct.unpack_from("<II6Q", elf, off + size * i)
        if kind != 1:
            continue
        require(
            last <= pa == va and pa + span <= limit and n <= span and file + n <= len(elf),
            "invalid ELF load interval",
        )
        if flags == 5:
            require(
                pa == base - (12 if kernel else 0) and file == 4096 and span == n,
                "unexpected executable mapping",
            )
        loads.append((flags, pa, elf[file : file + n]))
        last = pa + span
    require([flag for flag, _, _ in loads] == [4, 5, 4, 6], "bad ELF segment permissions")
    return loads


def load_kernel(elf):
    loads = segments(elf, KERNEL)
    boot = bytearray(MODULE)
    for _, pa, contents in loads:
        boot[pa : pa + len(contents)] = contents
    require(
        boot[KERNEL - 12 : KERNEL] == struct.pack("<3I", 0x1BADB002, 3, 0xE4524FFB),
        "missing Multiboot entry",
    )
    rw = loads[-1][1]
    require(rw == 0x181000, "unexpected boot memory layout")
    return boot, rw


def archive_header(app_length, args, length, *, stream=False):
    # Pack.form v1, one immutable /init, no environment, live devices or files.
    # Only the resident relay reserves several separately bounded requests.
    limit = 1024 * 1036
    if stream:
        require(args == ["relay"] and app_length > 0, "unexpected stream guest")
        limit = (2 << 20) - 4096 - app_length
    require(0 <= length <= limit and len(args) <= 7, "guest input limit")
    argv = ["/init", *args]
    head = bytearray(4096)
    table = 64 + len(argv) * 8
    pos = table + 32
    for i, arg in enumerate(argv + ["/init"]):
        require(re.fullmatch(r"[A-Za-z0-9:/_-]{1,32}", arg), "bad guest argument")
        struct.pack_into("<Q", head, 64 + i * 8, pos)
        head[pos : pos + len(arg)] = arg.encode("ascii")
        pos += len(arg) + 1
    struct.pack_into("<QQ", head, table + 8, 4096, app_length)
    end = 4096 + app_length
    struct.pack_into("<8s7Q", head, 0, b"FORMABI1", end + length, 1, len(argv), 0, 3000, 0, end)
    return head


def multiboot(length):
    require(4096 < length <= 2 << 20, "bad boot module")
    return struct.pack(
        "<7I36xII8x", 9, 640, (RAM >> 10) - 1024, 0, 0, 1, MBI + 64, MODULE, MODULE + length
    )


class Site(NamedTuple):
    address: int
    body: bytes
    op: str
    arg: int
    effect: str
    frame: int
    proc: str
    row: int


def linked(data, base):
    """One entry per linked instruction. Targets are local to this image."""
    name = "form-kernel" if base == KERNEL else "form-fip"
    elf = data["form-kernel.elf" if base == KERNEL else name]
    lines = iter(data[name + ".model"].decode("ascii").splitlines())
    require(
        next(lines).split() == ["form-model", "1", digest(elf), digest(data[name + ".work"])],
        "model does not describe these exact artifacts",
    )
    tag, start, span, entry, count = next(lines).split()
    require(tag == "text" and int(start, 16) == base and entry == "0", "bad entry")
    _, at, executable = segments(elf, base)[1]
    text = executable[base - at :]
    require(len(text) == int(span), "linked model does not cover executable text")
    end, expected = PREFIXES[base]
    require(digest(text[: end - base]) == expected, "unexpected machine veneer")
    sites = []
    ips = {}
    cursor = base
    for number, line in enumerate(lines):
        kind, i, at, op, effect, arg, frame, raw, proc, row = line.split()
        addr, body = int(at, 16), bytes.fromhex(raw)
        require(
            kind == "site"
            and int(i) == number
            and addr == cursor
            and 0 < len(body) <= 15
            and body == text[addr - base : addr - base + len(body)],
            "bad linked instruction",
        )
        require((proc == "@raw") == (addr < end), "raw profile boundary mismatch")
        sites.append(Site(addr, body, op, int(arg, 16), effect, int(frame), proc, int(row)))
        ips[addr] = number
        cursor += len(body)
    require(len(sites) == int(count) and cursor == base + int(span), "incomplete linked model")
    # All direct transfers have to agree with the linked native target. For
    # generated instructions the existing Form model supplies operands, not
    # source-level names or a trace of this particular guest.
    for addr, body, op, arg, *_ in sites:
        if addr >= end:
            require(
                len(op) == 1 and op in "01234ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuwxyz",
                f"unhandled model operation {op!r}",
            )
            if op in "CHIJKLMN":
                target = (
                    addr
                    + len(body)
                    + int.from_bytes(body[-1 if len(body) == 2 else -4 :], "little", signed=True)
                )
                require(ips.get(target) == arg, "model transfer mismatch")
    return sites


def lower(data, base, index, watch):
    sites = linked(data, base)
    ips = {site.address: index + i for i, site in enumerate(sites)}
    tape = bytearray()
    lookup = bytearray(4 * (sites[-1].address + len(sites[-1].body) - base))
    for pc, (addr, body, op, arg, _, _, proc, row) in enumerate(sites):
        struct.pack_into("<I", lookup, (addr - base) * 4, pc + index)
        if proc == "@raw":
            code, arg = veneer(addr, body, op, ips)
        else:
            if row == 0 and op == "x":
                watch[proc] = index + pc
            code = ord(op)
            if op in "CHIJKLMN":
                arg += index
        tape += struct.pack("<IIQ", code, addr, arg)
    return tape, lookup


def build(data, dest):
    watch = {}
    boot, rw = load_kernel(data["form-kernel.elf"])
    kernel, low = lower(data, KERNEL, 0, watch)
    app, high = lower(data, USER, len(kernel) // 16, watch)
    limits = dict(
        K_START=KERNEL,
        U_START=USER,
        U_OFFSET=len(kernel) // 16,
        K_BYTES=len(low) // 4,
        U_BYTES=len(high) // 4,
        SITE_COUNT=(len(kernel) + len(app)) // 16,
        MEM_BYTES=RAM,
        RW_START=rw,
        MBI=MBI,
        **{
            key.upper(): watch[key]
            for key in ("kernelStart", "kernelTrap", "fpSchedule", "fpTurn", "fpDispatch")
        },
    )
    for name, contents in (
        ("ram", boot),
        ("tape", kernel + app),
        ("map", low + high),
        ("init", data["form-fip"]),
    ):
        (dest / name).write_bytes(contents)
    (dest / "limits.h").write_text("".join(f"#define {k} {v}u\n" for k, v in limits.items()))
    return limits
