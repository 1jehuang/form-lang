"""Bounded post-boot stream. Only arc.py runs this module, with public data."""

import json
import os
import struct
import sys
from dataclasses import dataclass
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
STRIDES = (*device.STATE_SIZES, 1024)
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


@dataclass(frozen=True)
class Template:
    length: int
    state: tuple
    setup_ms: float


class Service(device.Appliance):
    def __init__(self, slots=1):
        started = monotonic_ns()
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
        check(slots in (1, 4), "unexpected guest count")
        self.slots = slots
        self.state = tuple(self.buffer(slots * n) for n in STRIDES)
        self.vm, self.ram, self.noise, self.log, self.cursor = self.state
        self.maximum = (2 << 20) - 4096 - self.app.size
        self.out = self.buffer(slots * (2 << 20))
        # The queue never accesses parent and sub-buffer concurrently. Each
        # handoff sees only its own machine, cursor, address space and console.
        self.regions = [
            tuple(
                buf.get_sub_region(slot * n, n) if slots > 1 else buf
                for buf, n in (
                    (self.vm, 1024),
                    (self.cursor, 1024),
                    (self.ram, image.RAM),
                    (self.out, 2 << 20),
                )
            )
            for slot in range(slots)
        ]
        print(
            f"{slots} slots, Warp setup {e.setup_ns / 1e6:.3f} ms, "
            f"total device setup {(monotonic_ns() - started) / 1e6:.3f} ms",
            file=sys.stderr,
            flush=True,
        )

    def buffer(self, size):
        return cl.Buffer(self.ctx, MF.READ_WRITE, size)

    def prepare(self, total, initial=None, template=None):
        check(0 <= total <= self.maximum, "stream length")
        check(
            initial is None
            or (len(initial) == total and template is None and self.slots == 1),
            "initial length",
        )
        self.total, self.size, self.seq = total, 0, 0
        self.uploads, self.events, self.restores = [], [], []
        self.start = image.MODULE + 4096 + self.app.size
        for _, _, _, out in self.regions:
            cl.enqueue_fill_buffer(self.q, out, np.uint8(0xA5), 0, total + 64)
        if template is not None:
            check(total == template.length, "wrong template length")
            for slot in range(self.slots):
                for buf, src, size in zip(
                    self.state, template.state, STRIDES, strict=True
                ):
                    check(src.size == size, "wrong template layout")
                    self.restores.append(
                        cl.enqueue_copy(
                            self.q, buf, src, byte_count=size, dst_offset=slot * size
                        )
                    )
            return
        for buf in (self.vm, self.cursor, self.log):
            cl.enqueue_fill_buffer(self.q, buf, np.uint32(0), 0, buf.size)
        for slot in range(self.slots):
            start = self.place(
                self.ram,
                self.noise,
                slot,
                ["relay"],
                initial or b"",
                self.uploads,
                stream_length=total,
            )
            check(start == self.start, "input tail not contiguous")

    def template(self, total):
        # A reset control, not a live stream. Only this public process can
        # clone slot zero. The template is never serialized, nor accepted as input.
        start = monotonic_ns()
        self.prepare(total)
        self.submit_window(OPEN, 0).wait()
        r = self.counters()
        audit(r, [], closed=False)
        check(
            r["total"] == total
            and not r["flags"]
            and not r["staged"]
            and not r["bytes"]
            and np.all(self.read(self.regions[0][3], total + 64) == 0xA5),
            "non-pristine entry",
        )
        state = tuple(self.buffer(n) for n in STRIDES)
        for dst, src in zip(state, self.state, strict=True):
            cl.enqueue_copy(self.q, dst, src, byte_count=dst.size)
        self.q.finish()
        return Template(total, state, (monotonic_ns() - start) / 1e6)

    def submit_window(self, op, end, *, seq=None, limit=LIMIT):
        event = self.serve(
            self.q,
            (self.slots,),
            (self.slots,),
            self.vm,
            self.cursor,
            self.ram,
            self.noise,
            self.out,
            np.uint32(end),
            self.log,
            self.app,
            *map(np.uint32, (self.total, op, self.seq if seq is None else seq, limit)),
        )
        self.events.append(event)
        return event

    def post(self, *messages):
        check(
            len(messages) == self.slots and len({len(m) for m in messages}) == 1,
            "mismatched slots",
        )
        end = self.size + len(messages[0])
        check(
            self.size < end <= min(self.total, self.size + 1024 * 1036)
            and self.seq < 32,
            "invalid post",
        )
        for (_, _, ram, _), raw in zip(self.regions, messages, strict=True):
            self.uploads.append(
                cl.enqueue_copy(
                    self.q,
                    ram,
                    raw,
                    dst_offset=self.start + self.size,
                    is_blocking=False,
                )
            )
        event = self.submit_window(POST, end)
        self.size = end
        self.seq += 1
        return event

    def counters(self, slot=0):
        vm, cursor, _, _ = self.regions[slot]
        regs = self.read(vm, 4 * len(device.FIELDS)).view("<u4")
        report = dict(zip(device.FIELDS, map(int, regs), strict=True))
        values = struct.unpack("<8I2Q2I", self.read(cursor, 56))
        report.update(zip(CURSOR, values, strict=True))
        return report

    def guard(self):
        tail = np.empty(64, np.uint8)
        for _, _, _, out in self.regions:
            cl.enqueue_copy(self.q, tail, out, src_offset=self.total, is_blocking=True)
            check(np.all(tail == 0xA5), "output overrun")

    def durations(self):
        return [round(t / 1e6, 6) for t in timing.durations(device.stamps(self.events))]

    def dispatch(self, batches, *, forge=None):
        for batch in batches:
            self.reserve(batch)
        begin = self.size
        self.post(*(batch.request for batch in batches))
        return [
            self.candidate(slot, batch, begin, slot == forge)
            for slot, batch in enumerate(batches)
        ]

    def candidate(self, slot, batch, begin, forge):
        # A separate read-only input prevents a matching change in both the
        # module and its relay from becoming a valid candidate.
        original = batch.request
        if forge:
            original = original[:-1] + bytes([original[-1] ^ 1])
        witness = cl.Buffer(self.ctx, MF.READ_ONLY | MF.COPY_HOST_PTR, hostbuf=original)
        batch.src = self.buffer(len(original))
        gate = self.stage(
            self.q,
            GATE,
            GATE,
            *self.regions[slot],
            witness,
            batch.src,
            *map(np.uint32, (begin, self.seq, batch.jobs)),
        )
        return gate, self.compile_batch(batch)

    def compile_batch(self, batch):
        return self.engine.compile(
            self.q,
            (LANES * batch.groups,),
            (LANES,),
            batch.src,
            np.uint32(batch.width),
            np.uint32(drive.TILE),
            batch.dst,
        )

    def close(self, batches):
        check(
            len(batches) == self.seq * self.slots
            and self.seq > 0
            and all(
                sum(len(b.request) for b in batches[i :: self.slots])
                == self.total
                == self.size
                for i in range(self.slots)
            ),
            "incomplete compiler stream",
        )
        self.submit_window(FINISH, self.total)
        # No fabricated guest exit per request. Check the entire contiguous
        # console stream once, then give retire a copy of that actual verdict.
        admit = [
            self.admit(
                self.q,
                GATE,
                GATE,
                vm,
                ram,
                np.uint32(self.start),
                np.uint32(self.total // 1036),
                out,
            )
            for vm, _, ram, out in self.regions
        ]
        receipts = []
        for i, b in enumerate(batches):
            vm = self.regions[i % self.slots][0]
            record = self.buffer(vm.size)
            cl.enqueue_copy(self.q, record, vm)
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

    def collect(self, batches, receipts, *, erased_slot=None, underflow=None):
        # close() already fenced the last retire. Keep the transfer events
        # alive through the final ordered read, rather than waiting twice per
        # batch. Never start CPU verification from provisional device bytes.
        verdicts = np.empty(len(batches), dtype="<u4")
        offset = 4 * device.FIELDS.index("flags")
        transfers = []
        for i, (batch, (record, _)) in enumerate(zip(batches, receipts, strict=True)):
            transfers.append(
                cl.enqueue_copy(
                    self.q,
                    verdicts[i : i + 1],
                    record,
                    src_offset=offset,
                    is_blocking=False,
                )
            )
            transfers.append(
                cl.enqueue_copy(self.q, batch.reply, batch.dst, is_blocking=False)
            )
        transfers[-1].wait()
        reference_ns = 0
        for i, (batch, flags) in enumerate(zip(batches, verdicts, strict=True)):
            self.check_reply(batch, flags)
            if i % self.slots == erased_slot:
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
                start = monotonic_ns()
                batch.reference(4)
                reference_ns += monotonic_ns() - start
        return reference_ns / 1e6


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


def stream(vm, batches, template=None):
    lengths = [len(b.request) for b in batches[:: vm.slots]]
    total = sum(lengths)
    cpu, start = compare.cpu_ms(), monotonic_ns()
    vm.prepare(total, template=template)
    if template is None:
        vm.submit_window(OPEN, 0).wait()
    else:
        vm.restores[-1].wait()
    ready = monotonic_ns()
    events = []
    for i in range(0, len(batches), vm.slots):
        events.extend(vm.dispatch(batches[i : i + vm.slots]))
        events[-1][1].wait()  # No request bytes for the next window before this event.
    staged = monotonic_ns()
    final, receipts = vm.close(batches)
    vm.guard()
    for slot in range(vm.slots):
        r = vm.counters(slot)
        audit(r, lengths, closed=True)
        check(
            r["staged"] == len(lengths) and r["bytes"] == total and r["flags"] == 1,
            "whole stream admission missing",
        )
    settled = monotonic_ns()
    reference = vm.collect(batches, receipts)
    stop, cpu = monotonic_ns(), compare.cpu_ms() - cpu
    os_times = vm.durations()
    kernels = timing.durations(device.stamps([ev for _, ev in events]))
    gates = timing.durations(
        device.stamps([ev for ev, _ in events] + final + [ev for _, ev in receipts])
    )
    restore = sum(timing.durations(device.stamps(vm.restores)))
    check(
        sum(kernels) + sum(gates) + sum(os_times) * 1e6 + restore <= settled - start,
        "invalid device clocks",
    )
    return {
        "wall_ms": (stop - start) / 1e6,
        "cpu_ms": cpu,
        "open_ms": (ready - start) / 1e6,
        "post_ms": (staged - ready) / 1e6,
        "close_ms": (settled - staged) / 1e6,
        "check_ms": reference,
        "collect_ms": (stop - settled) / 1e6,
        "restore_ms": restore / 1e6,
        "template_ms": template.setup_ms if template else 0,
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
    for stale in (0, 2, 0xFFFFFFFF):
        vm.prepare(2)
        vm.submit_window(OPEN, 0).wait()
        vm.post(b"a").wait()
        vm.submit_window(POST, 2, seq=stale).wait()
        r = vm.counters()
        check(
            r["phase"] == REFUSED and r["error"] == 19 and r["written"] == 1,
            "sequence replay",
        )
        vm.submit_window(POST, 2).wait()
        check(vm.counters()["phase"] == REFUSED, "revived rejected stream")
    vm.prepare(33)
    vm.submit_window(OPEN, 0).wait()
    for i in range(32):
        vm.post(bytes([i])).wait()
    audit(vm.counters(), [1] * 32, closed=False)
    vm.submit_window(POST, 33).wait()
    check(vm.counters()["error"] == 19, "33rd window accepted")
    vm.prepare(1)
    vm.submit_window(OPEN, 0).wait()
    budget = vm.counters()["steps"] + 2
    vm.prepare(1)
    vm.submit_window(OPEN, 0, limit=budget).wait()
    audit(vm.counters(), [], closed=False)
    vm.submit_window(POST, 1, limit=budget).wait()
    r = vm.counters()
    check(
        r["phase"] == REFUSED and r["steps"] == budget and r["error"] == 16,
        "credit restarted on resume",
    )
    vm.prepare(1)
    vm.submit_window(OPEN, 0).wait()
    vm.submit_window(POST, 1, limit=LIMIT - 1).wait()
    check(vm.counters()["error"] == 19, "changed credit accepted")
    vm.prepare(1)
    vm.submit_window(OPEN, 0).wait()
    cl.enqueue_copy(vm.q, vm.cursor, struct.pack("<I", 0), dst_offset=24)
    vm.post(b"x").wait()
    check(vm.counters()["error"] == 16, "bulk credit restarted on resume")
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
        _, compiled = vm.dispatch(
            [batch], forge=0 if failure == "witness" and i == 3 else None
        )[0]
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
        erased_slot=0 if erased else None,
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
        ("check_words", 10 * 513, 4160),
    ]:
        src = cl.Buffer(
            vm.ctx, MF.READ_ONLY | MF.COPY_HOST_PTR, hostbuf=os.urandom(4096)
        )
        storage, errors = vm.buffer(count * stride), vm.buffer(count * 4)
        for buf in (storage, errors):
            cl.enqueue_fill_buffer(vm.q, buf, np.uint8(0xA5), 0, buf.size)
        inputs = () if name == "check_words" else (src,)
        cl.Kernel(vm.program, name)(vm.q, (count,), None, *inputs, storage, errors)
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
    full = vm.maximum // 1036
    batches = [
        drive.Batch(vm.engine, [device.cases.source(f"i+{k}") for k in range(n)], 1024)
        for n in (1024, full - 1024)
    ]
    stream(vm, batches)
    print(
        "maximum complete archive", full, "functions, independently checked", flush=True
    )


def differential(vm):
    control = device.Appliance()
    for jobs in (1, 256, 1024):
        original = device.workload(control, jobs)
        expected = control.compile(original, slices=128)
        actual = device.workload(vm, jobs)
        check(original.request == actual.request, "different input fixtures")
        stream(vm, [actual])
        r = vm.counters()
        check(actual.objects == original.objects, "different ELF streams")
        check(
            vm.read(vm.out, vm.total).tobytes() == original.request, "different stdout"
        )
        keys = (
            "done",
            "status",
            "error",
            "boots",
            "traps",
            "faults",
            "syscalls",
            "schedule",
            "turns",
            "dispatches",
            "written",
            "exit_seen",
            "pending",
            "stage",
            "rnd",
        )
        check(
            all(r[k] == expected[k] for k in keys), f"changed guest control flow: {r}"
        )
        trace = vm.read(vm.log, r["trace"]).tobytes()
        check(
            trace == expected["trace_text"],
            f"changed guest trace: {trace}, {expected['trace_text']}",
        )
        print(
            "matched interpreter",
            jobs,
            "turns",
            r["turns"],
            "syscalls",
            r["syscalls"],
            "faults native/interpreted",
            r["faults"],
            expected["faults"],
            flush=True,
        )


def peers(vm):
    # A poisoned witness is session-fatal in slot 1. A late tile failure in
    # slot 2 erases only that batch. All other independent outputs must match.
    total = 2 * 2072
    template = vm.template(total)
    try:
        vm.prepare(total - 1, template=template)
    except ValueError as err:
        check("wrong template length" in str(err), "incorrect template refusal")
    else:
        raise ValueError("wrong template accepted")
    for reset in (False, True):
        vm.prepare(total, template=template if reset else None)
        if reset:
            vm.restores[-1].wait()
        else:
            vm.submit_window(OPEN, 0).wait()
        batches = []
        for step in (0, 1):
            row = []
            for slot in range(4):
                salt = int.from_bytes(os.urandom(2), "little") + 65536 * (
                    slot + 4 * step
                )
                tail = "1023-i" if step and slot == 2 else "i*i"
                row.append(
                    drive.Batch(
                        vm.engine,
                        [device.cases.source(f"i+{salt}"), device.cases.source(tail)],
                        1025,
                    )
                )
            batches.extend(row)
            vm.dispatch(row, forge=1 if step else None)[-1][1].wait()
            for slot in range(4):
                r = vm.counters(slot)
                check(not r["flags"], "early publication")
                if step and slot == 1:
                    check(
                        r["error"] == 18 and r["phase"] == REFUSED,
                        "neighbor not refused",
                    )
                else:
                    audit(r, [2072] * (step + 1), closed=False)
        _, receipts = vm.close(batches)
        vm.guard()
        vm.collect(batches, receipts, erased_slot=1, underflow=6)
        for slot in (0, 2, 3):
            audit(vm.counters(slot), [2072] * 2, closed=True)
    print(
        "four separate guest states: fresh and reset witness and tile isolation passed",
        flush=True,
    )


def preloaded(vm, batches):
    # KVM gets the whole group at boot, so let it queue every compile before
    # waiting. Only the trusted parent has KVM. It clocks the entire exchange.
    cpu = compare.cpu_ms()
    print("ready", flush=True)
    transfers, kernels = [], []
    for b in batches:
        raw = sys.stdin.buffer.read(len(b.request))
        check(raw == b.request, "changed KVM payload")
        cl.enqueue_fill_buffer(vm.q, b.dst, np.uint8(0xA5), 0, b.reply.size)
        transfers.append(cl.enqueue_copy(vm.q, b.src, raw, is_blocking=False))
        kernels.append(vm.compile_batch(b))
    for b in batches:
        transfers.append(cl.enqueue_copy(vm.q, b.reply, b.dst, is_blocking=False))
    transfers[-1].wait()
    reference = 0
    for b in batches:
        b.status = b.reply[: 16 * b.groups].view("<u4").reshape(-1, 4)
        b.objects = memoryview(b.reply)[16 * b.groups :]
        b.complete()
        start = monotonic_ns()
        b.reference(4)
        reference += monotonic_ns() - start
    return {
        "cpu_ms": compare.cpu_ms() - cpu,
        "check_ms": reference / 1e6,
        "compiler_ms": [t / 1e6 for t in timing.durations(device.stamps(kernels))],
    }


def bench(vm):
    sys.path.append(str(GUEST))
    import group

    jobs = int(sys.argv[2])
    for n in group.SHAPES[jobs]:
        template = vm.template(n * jobs * 1036)
        for trial, mode in group.schedule(vm.slots, n):
            batches = [device.workload(vm, jobs) for _ in range(vm.slots * n)]
            for b in batches:
                check(
                    image.digest(b.request) == compare.ANSWERS[jobs][0],
                    "fixture mismatch",
                )
            if mode == "kvm":
                row = preloaded(vm, batches)
            elif mode == "direct":
                row = direct(vm, batches[0])
            else:
                row = stream(vm, batches, template if mode == "reset" else None)
            print(
                json.dumps(
                    {
                        "path": mode,
                        "jobs": jobs,
                        "parallel": vm.slots,
                        "posts": n,
                        "trial": trial,
                        **row,
                    }
                ),
                flush=True,
            )
            # Extra fixture check outside all timers, never in place of the
            # live reference. Parent requires this ack before recording a row.
            for b in batches:
                compare.verify(jobs, b.objects)
            print("verified", flush=True)
            del batches
        del template


if __name__ == "__main__":
    mode = sys.argv[1]
    run = {
        "check": verify,
        "differential": differential,
        "peers": peers,
        "bench": bench,
        "cohort": bench,
    }
    run[mode](Service(4 if mode in ("peers", "cohort") else 1))
