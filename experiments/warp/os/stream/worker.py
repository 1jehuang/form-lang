"""Bounded post-boot stream. Only arc.py runs this module, with public data."""

import json
import os
import struct
import sys
from pathlib import Path
from time import monotonic_ns

if Path(__file__) != Path("/guest/worker.py") or not sys.flags.isolated:
    sys.exit("use stream/arc.py")
sys.path.append("/opt/warp/os")
import device
from device import GUEST, LANES, MF, check, cl, compare, drive, image, np, timing

OPEN, POST, FINISH, ONESHOT = range(4)
WAITING, CLOSED, REFUSED = 1, 2, 3
LIMIT = 2097152
GATE = (512,)
CURSOR = [
    "phase",
    "seq",
    "total",
    "pulled",
    "reads",
    "sweeps",
    "bulk",
    "limit",
    "sp",
    "failed",
    "staged",
    "bytes",
]


class Service(device.Appliance):
    def __init__(self):
        self.engine = e = drive.Engine()
        self.ctx = e.ctx
        gpu = e.ctx.devices[0]
        check("cl_khr_throttle_hints" in gpu.extensions.split(), "no throttled waits")
        self.q = e.q = cl.CommandQueue(
            e.ctx,
            properties=[
                cl.queue_properties.PROPERTIES,
                cl.command_queue_properties.PROFILING_ENABLE,
                device.CL_QUEUE_THROTTLE_KHR,
                device.CL_QUEUE_THROTTLE_LOW_KHR,
            ],
        )
        check(
            not self.q.properties
            & cl.command_queue_properties.OUT_OF_ORDER_EXEC_MODE_ENABLE,
            "in-order queue required",
        )
        blob = (GUEST / "resident.bin").read_bytes()
        program = self.program = cl.Program(e.ctx, [gpu], [blob]).build()
        self.serve, self.admit, self.retire = (
            cl.Kernel(program, k) for k in ("serve", "admit", "retire")
        )
        self.stage = cl.Kernel(program, "stage_window")
        self.kernel, self.app = (
            cl.Buffer(
                e.ctx, MF.READ_ONLY | MF.COPY_HOST_PTR, hostbuf=(GUEST / k).read_bytes()
            )
            for k in ("ram", "init")
        )
        self.vm, self.ram, self.noise, self.log = (
            self.buffer(n) for n in device.STATE_SIZES
        )
        self.cursor = self.buffer(56)
        self.maximum = (2 << 20) - 4096 - self.app.size
        self.out = self.buffer(self.maximum + 64)

    def buffer(self, size):
        return cl.Buffer(self.ctx, MF.READ_WRITE, size)

    def prepare(self, total, initial=None):
        check(0 <= total <= self.maximum, "stream length")
        check(initial is None or len(initial) == total, "initial length")
        self.total, self.size, self.seq = total, 0, 0
        self.uploads, self.events = [], []
        for buf in (self.vm, self.cursor, self.log):
            cl.enqueue_fill_buffer(self.q, buf, np.uint32(0), 0, buf.size)
        cl.enqueue_fill_buffer(self.q, self.out, np.uint8(0xA5), 0, total + 64)
        self.start = self.place(
            self.ram,
            self.noise,
            0,
            ["relay"],
            initial or b"",
            self.uploads,
            stream_length=total,
        )
        check(
            self.start == image.MODULE + 4096 + self.app.size,
            "input tail not contiguous",
        )

    def submit_window(self, op, end, *, seq=None, limit=LIMIT, wait_for=None):
        event = self.serve(
            self.q,
            (1,),
            (1,),
            self.vm,
            self.cursor,
            self.ram,
            self.noise,
            self.out,
            np.uint32(end),
            self.log,
            self.app,
            *map(np.uint32, (self.total, op, self.seq if seq is None else seq, limit)),
            wait_for=wait_for,
        )
        self.events.append(event)
        return event

    def post(self, raw):
        end = self.size + len(raw)
        check(self.size < end <= self.total and self.seq < 32, "invalid post")
        self.uploads.append(
            cl.enqueue_copy(
                self.q,
                self.ram,
                raw,
                dst_offset=self.start + self.size,
                is_blocking=False,
            )
        )
        event = self.submit_window(POST, end)
        self.size = end
        self.seq += 1
        return event

    def counters(self):
        regs = self.read(self.vm, 4 * len(device.FIELDS)).view("<u4")
        report = dict(zip(device.FIELDS, map(int, regs), strict=True))
        values = struct.unpack("<8I2Q2I", self.read(self.cursor, 56))
        report.update(zip(CURSOR, values, strict=True))
        return report

    def guard(self):
        tail = np.empty(64, np.uint8)
        cl.enqueue_copy(self.q, tail, self.out, src_offset=self.total, is_blocking=True)
        check(np.all(tail == 0xA5), "output overrun")

    def durations(self):
        return [round(t / 1e6, 6) for t in timing.durations(device.stamps(self.events))]

    def dispatch(self, batch, *, forge=False):
        # A separate read-only input prevents a matching change in both the
        # module and its relay from becoming a valid candidate.
        self.reserve(batch)
        original = batch.request
        if forge:
            original = original[:-1] + bytes([original[-1] ^ 1])
        witness = cl.Buffer(self.ctx, MF.READ_ONLY | MF.COPY_HOST_PTR, hostbuf=original)
        batch.src = self.buffer(len(original))
        begin = self.size
        self.post(batch.request)
        gate = self.stage(
            self.q,
            GATE,
            GATE,
            self.vm,
            self.cursor,
            self.ram,
            self.out,
            witness,
            batch.src,
            *map(np.uint32, (begin, self.seq, batch.jobs)),
        )
        compiled = self.engine.compile(
            self.q,
            (LANES * batch.groups,),
            (LANES,),
            batch.src,
            np.uint32(batch.width),
            np.uint32(drive.TILE),
            batch.dst,
        )
        return gate, compiled

    def close(self, batches):
        check(
            sum(len(b.request) for b in batches) == self.total == self.size,
            "incomplete compiler stream",
        )
        self.submit_window(FINISH, self.total)
        # No fabricated guest exit per request. Check the entire contiguous
        # console stream once, then give retire a copy of that actual verdict.
        admit = self.admit(
            self.q,
            GATE,
            GATE,
            self.vm,
            self.ram,
            np.uint32(self.start),
            np.uint32(self.total // 1036),
            self.out,
        )
        receipts = []
        for b in batches:
            record = self.buffer(self.vm.size)
            cl.enqueue_copy(self.q, record, self.vm)
            last = self.retire(
                self.q,
                GATE,
                GATE,
                record,
                b.dst,
                *map(
                    np.uint32,
                    (
                        b.groups,
                        b.width,
                        b.tiles,
                        drive.TILE,
                        b.quantum,
                        b.reply.size // 4,
                    ),
                ),
            )
            receipts.append((record, last))
        last.wait()
        return admit, receipts

    def collect(self, batches, receipts, *, erased=False, underflow=None):
        for i, (batch, (record, _)) in enumerate(zip(batches, receipts, strict=True)):
            flags = int(self.read(record, 4 * len(device.FIELDS)).view("<u4")[-1])
            self.receive(
                batch, {"flags": flags}
            )  # Includes erasure on any failed gate.
            if erased:
                check(flags == 0, "invalid stream released a candidate")
            elif i == underflow:
                check(
                    flags == 1
                    and batch.status[-1, 0] == 4
                    and not np.any(batch.status[:-1, 0]),
                    "wrong last-entry failure",
                )
            else:
                check(flags == 2, f"uncommitted result {i}: {batch.status[:2]}")
                batch.complete()
                batch.reference(4)


def audit(r, lengths, *, closed, single=False):
    reads = sum((n + 65535) // 65536 for n in lengths)
    writes = sum((n + 16383) // 16384 for n in lengths)
    expected = {
        "boots": 1,
        "schedule": 1,
        "written": sum(lengths),
        "pulled": sum(lengths),
        "reads": reads + closed,
        "sweeps": reads + 2 * closed,
        "turns": 3 * (reads + closed),
        "dispatches": 3 * (reads + closed),
        "syscalls": reads + writes + 2 * closed,
        "seq": 0 if single else len(lengths),
        "slices": 1 if single else 1 + len(lengths) + closed,
        "phase": CLOSED if closed else WAITING,
        "done": int(closed),
        "exit_seen": int(closed),
        "failed": 0,
        "error": 0,
        "status": 0,
        "pending": 0,
        "stage": 0,
    }
    check(
        all(r[k] == v for k, v in expected.items())
        and r["traps"] == r["faults"] + r["syscalls"],
        f"bad stream counters: {r}, expected: {expected}",
    )


def stream(vm, batches):
    lengths = [len(b.request) for b in batches]
    total = sum(lengths)
    cpu, start = compare.cpu_ms(), monotonic_ns()
    vm.prepare(total)
    vm.submit_window(OPEN, 0).wait()
    ready = monotonic_ns()
    events = []
    for b in batches:
        gate, compiled = vm.dispatch(b)
        compiled.wait()  # No request bytes for the next window before this event.
        events.append((gate, compiled))
    staged = monotonic_ns()
    final, receipts = vm.close(batches)
    r = vm.counters()
    vm.guard()
    audit(r, lengths, closed=True)
    check(
        r["staged"] == len(batches) and r["bytes"] == total and r["flags"] == 1,
        "whole stream admission missing",
    )
    settled = monotonic_ns()
    vm.collect(batches, receipts)
    stop, cpu = monotonic_ns(), compare.cpu_ms() - cpu
    os_times = vm.durations()
    kernels = timing.durations(device.stamps([ev for _, ev in events]))
    gates = timing.durations(
        device.stamps([ev for ev, _ in events] + [final] + [ev for _, ev in receipts])
    )
    check(
        sum(kernels) + sum(gates) + sum(os_times) * 1e6 <= stop - start,
        "invalid device clocks",
    )
    return {
        "wall_ms": (stop - start) / 1e6,
        "cpu_ms": cpu,
        "open_ms": (ready - start) / 1e6,
        "post_ms": (staged - ready) / 1e6,
        "close_ms": (settled - staged) / 1e6,
        "check_ms": (stop - settled) / 1e6,
        "os_ms": os_times,
        "compiler_ms": [v / 1e6 for v in kernels],
        "gates_ms": sum(gates) / 1e6,
        "turns": r["turns"],
        "syscalls": r["syscalls"],
        "ticks": r["steps"],
    }


def direct(vm, batch):
    cpu, start = compare.cpu_ms(), monotonic_ns()
    vm.reserve(batch)
    vm.prepare(len(batch.request), batch.request)
    boot = vm.submit_window(ONESHOT, vm.total)
    a, compiled, end = vm.enqueue(batch, vm.vm, vm.ram, vm.out, vm.start)
    end.wait()
    r = vm.counters()
    vm.guard()
    audit(r, [vm.total], closed=True, single=True)
    vm.receive(batch, r)
    vm.verify(batch, r)
    elapsed, cpu = monotonic_ns() - start, compare.cpu_ms() - cpu
    events = timing.profile(device.stamps([boot, a, compiled, end]), 1, elapsed)
    return {
        "wall_ms": elapsed / 1e6,
        "cpu_ms": cpu,
        "os_ms": vm.durations(),
        "check_ms": r["check_us"] / 1000,
        "compiler_ms": [events["compile_us"] / 1000],
        "gates_ms": events["handoff_us"] / 1000,
        "turns": r["turns"],
        "syscalls": r["syscalls"],
        "ticks": r["steps"],
    }


def binary(vm, lengths):
    total = sum(lengths)
    vm.prepare(total)
    vm.submit_window(OPEN, 0).wait()
    previous = vm.counters()
    audit(previous, [], closed=False)
    data = b""
    for i, length in enumerate(lengths):
        chunk = os.urandom(length)
        data += chunk
        vm.post(chunk).wait()
        now = vm.counters()
        audit(now, lengths[: i + 1], closed=False)
        check(
            now["sp"] == previous["sp"]
            and now["steps"] > previous["steps"]
            and now["bulk"] < previous["bulk"]
            and not now["flags"],
            "reset between arrivals",
        )
        check(
            vm.read(vm.out, total + 64).tobytes() == data.ljust(total + 64, b"\xa5"),
            "wrong or premature prefix",
        )
        previous = now
    vm.submit_window(FINISH, total).wait()
    final = vm.counters()
    audit(final, lengths, closed=True)
    check(
        vm.read(vm.out, total + 64).tobytes() == data + b"\xa5" * 64,
        "wrong terminal result",
    )
    vm.submit_window(FINISH, total).wait()
    check(vm.counters()["phase"] == REFUSED, "duplicate finish accepted")
    vm.prepare(total, data)
    vm.submit_window(ONESHOT, total).wait()
    reference = vm.counters()
    audit(reference, [total] if total else [], closed=True, single=True)
    check(
        vm.read(vm.out, total + 64).tobytes() == data + b"\xa5" * 64,
        "unsplit output differs",
    )
    if all(n % 65536 == 0 for n in lengths[:-1]):
        for k in (
            "steps",
            "bulk",
            "traps",
            "faults",
            "turns",
            "syscalls",
            "reads",
            "sweeps",
            "trace",
        ):
            check(final[k] == reference[k], f"changed unsplit {k}")
    print(
        "live input",
        lengths,
        "turns",
        final["turns"],
        "syscalls",
        final["syscalls"],
        flush=True,
    )


def reject(vm):
    for op, cap, seq in (
        (OPEN, 0, 0),
        (POST, 0, 0),
        (POST, 2, 0),
        (POST, 1, 1),
        (FINISH, 1, 0),
    ):
        vm.prepare(1)
        vm.submit_window(OPEN, 0).wait()
        vm.submit_window(op, cap, seq=seq).wait()
        r = vm.counters()
        check(
            r["phase"] == REFUSED and r["error"] == 19 and not r["turns"],
            "bad stream accepted",
        )
    vm.prepare(0)
    vm.submit_window(OPEN, 0, limit=1).wait()
    check(vm.counters()["error"] == 16, "missing budget refusal")
    vm.prepare(1)
    vm.submit_window(OPEN, 0).wait()
    # Mutate only the suspended failed word. A fresh schedule would lose it.
    cl.enqueue_copy(vm.q, vm.cursor, struct.pack("<Q", 1), dst_offset=40)
    vm.post(b"x").wait()
    check(vm.counters()["failed"] == 1, "lost sticky bit")
    vm.submit_window(FINISH, 1).wait()
    r = vm.counters()
    check(
        r["phase"] == REFUSED and r["status"] and not r["flags"],
        "lost failed settlement",
    )
    print(
        "duplicate, empty, overlong, stale, early EOF, budget and sticky fault rejected",
        flush=True,
    )


def challenge(vm, failure=None):
    # No source bytes exist at boot. Generate each input only after the
    # preceding candidate has finished. Include two functions in each batch.
    vm.prepare(4 * 2 * 1036)
    vm.submit_window(OPEN, 0).wait()
    audit(vm.counters(), [], closed=False)
    batches, constants = [], []
    for i in range(4):
        k = 65536 * i + int.from_bytes(os.urandom(2), "little")
        constants.append(k)
        bad = failure == "arithmetic" and i == 2
        batch = drive.Batch(
            vm.engine,
            [
                device.cases.source(f"i+{k}"),
                device.cases.source("63-i" if bad else "i*i"),
            ],
            65,
        )
        batches.append(batch)
        _, compiled = vm.dispatch(batch, forge=failure == "witness" and i == 3)
        compiled.wait()
        r = vm.counters()
        if failure == "witness" and i == 3:
            check(r["phase"] == REFUSED and r["error"] == 18, "forged copy accepted")
        else:
            audit(r, [2072] * (i + 1), closed=False)
            check(r["staged"] == i + 1 and not r["flags"], "premature publication")
    if failure == "relay":
        # A changed console byte AFTER all compiles must still erase all replies.
        tail = batches[-1].request[-1] ^ 1
        cl.enqueue_copy(vm.q, vm.out, bytes([tail]), dst_offset=vm.size - 1)
    _, receipts = vm.close(batches)
    vm.guard()
    erased = failure in ("witness", "relay")
    vm.collect(
        batches,
        receipts,
        erased=erased,
        underflow=2 if failure == "arithmetic" else None,
    )
    if not erased:
        audit(vm.counters(), [2072] * 4, closed=True)
        for i, (batch, k) in enumerate(zip(batches, constants, strict=True)):
            if failure == "arithmetic" and i == 2:
                continue
            for j, expected in enumerate(
                ([x + k for x in range(65)], [x * x for x in range(65)])
            ):
                offset = j * batch.stride + drive.PREFIX
                check(
                    list(struct.unpack_from("<65I", batch.objects, offset)) == expected,
                    "bad integer table",
                )
    if failure is None:
        last = batches[-1]
        last.objects[-1] ^= 1
        try:
            last.reference(4)
        except ValueError as exc:
            check("mismatch" in str(exc), "not an object mismatch")
        else:
            raise ValueError("mutated object accepted")
    print(
        "4 post-boot compiler messages, control:",
        failure or "live + object mutation",
        flush=True,
    )


def primitives(vm):
    for name, count, stride in [
        ("check_frames", 20480, 2 * (4160 + 1024)),
        ("check_blocks", 2 * (4097 + 16 * 128), 4128),
    ]:
        src = cl.Buffer(
            vm.ctx, MF.READ_ONLY | MF.COPY_HOST_PTR, hostbuf=os.urandom(4096)
        )
        storage, errors = vm.buffer(count * stride), vm.buffer(count * 4)
        for buf in (storage, errors):
            cl.enqueue_fill_buffer(vm.q, buf, np.uint8(0xA5), 0, buf.size)
        cl.Kernel(vm.program, name)(vm.q, (count,), None, src, storage, errors)
        check(not np.any(vm.read(errors, errors.size)), f"wrong {name} result")
        print(count, name, "matched", flush=True)


def verify(vm):
    primitives(vm)
    for lengths in (
        [],
        [1, 1],
        [65536, 1],
        [1, 3, 16384, 16385, 65535, 65537],
        [65536, 131072, 262144, 524288, 1048576, vm.maximum - 31 * 65536],
    ):
        binary(vm, lengths)
    reject(vm)
    for failure in (None, "arithmetic", "witness", "relay"):
        challenge(vm, failure)


def bench(vm):
    for jobs in (1, 256, 1024):
        lengths = [0, 1, 4, 32] if jobs == 1 else [0, 1, 4] if jobs == 256 else [0, 1]
        for trial in range(4):
            for n in lengths:
                batches = [device.workload(vm, jobs) for _ in range(n or 1)]
                for b in batches:
                    check(
                        image.digest(b.request) == compare.ANSWERS[jobs][0],
                        "fixture mismatch",
                    )
                row = stream(vm, batches) if n else direct(vm, batches[0])
                for b in batches:
                    compare.verify(b.jobs, b.objects)
                print(
                    json.dumps(
                        dict(
                            path="stream" if n else "direct",
                            jobs=jobs,
                            posts=n or 1,
                            trial=trial,
                            **row,
                        )
                    ),
                    flush=True,
                )
            lengths = lengths[1:] + lengths[:1]


if __name__ == "__main__":
    {"check": verify, "bench": bench}[sys.argv[1]](Service())
