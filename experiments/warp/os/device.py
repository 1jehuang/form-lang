"""Only the fixed lab shell starts this module. No device fallback."""

import json
import os
import sys
from dataclasses import dataclass
from datetime import UTC, datetime
from pathlib import Path
from statistics import median
from time import perf_counter_ns, process_time_ns, thread_time_ns

if Path(__file__) != Path("/opt/warp/os/device.py") or not sys.flags.isolated:
    sys.exit("use pilot.py")
sys.path.extend(["/packages", "/lab"])
import cases
import drive  # Also enforces no privileges, no network, no home/card device.
import numpy as np
import pyopencl as cl

sys.path.append("/opt/warp/os")
import compare
import image
import timing

MF = cl.mem_flags
GUEST = Path("/guest")
LANES = drive.LANES
SLICE = 32768
STATE_SIZES = (1024, image.RAM, 1040, 1024)
# cl_khr_throttle_hints, not exported by the pinned PyOpenCL binding.
CL_QUEUE_THROTTLE_KHR = 0x1097
CL_QUEUE_THROTTLE_LOW_KHR = 1 << 2
FIELDS = [
    "done",
    "status",
    "error",
    "pc",
    "steps",
    "user",
    "boots",
    "traps",
    "syscalls",
    "faults",
    "schedule",
    "turns",
    "dispatches",
    "written",
    "trace",
    "slices",
    "stage",
    "tag",
    "left",
    "exit_seen",
    "rnd",
    "cmos",
    "cf",
    "zf",
    "pending",
    "flags",
]


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def stamps(events):
    return [(event.profile.start, event.profile.end) for event in events]


def seed():
    # No clock-driven scheduling. One CMOS sample plus finite fresh entropy.
    dt = datetime.now(UTC)
    cmos = [
        dt.second,
        0,
        dt.minute,
        0,
        dt.hour,
        0,
        0,
        dt.day,
        dt.month,
        dt.year % 100,
        0,
        6,
        0,
        128,
        0,
        0,
    ]
    return os.urandom(1024) + bytes(cmos)


@dataclass(frozen=True)
class CleanBoot:
    # Device buffers only. No serialized images, user state, output or code
    # caches. Same public test process and boot entropy, never another tenant.
    size: int
    start: int
    state: tuple
    steps: int


class Appliance:
    def __init__(self, slots=1):
        e = self.engine = drive.Engine()
        self.ctx = e.ctx
        # The default Intel queue can spin for much of a boot even when the
        # application only waits once. Request a low-power wait, not a CPU
        # polling loop or a callback for every slice.
        check(
            "cl_khr_throttle_hints" in self.ctx.devices[0].extensions.split(),
            "expected Intel queue throttle hints",
        )
        self.q = e.q = cl.CommandQueue(
            self.ctx,
            properties=[
                cl.queue_properties.PROPERTIES,
                cl.command_queue_properties.PROFILING_ENABLE,
                CL_QUEUE_THROTTLE_KHR,
                CL_QUEUE_THROTTLE_LOW_KHR,
            ],
        )
        self.sites = (GUEST / "tape").read_bytes()
        code = (GUEST / "machine.cl").read_text()
        if sys.argv[1] == "verify-guests":
            code += (GUEST / "test_frames.cl").read_text()
        prog = cl.Program(self.ctx, code).build(options=["-cl-std=CL1.2"])
        self.boot, self.admit, self.retire = (
            cl.Kernel(prog, n) for n in ("boot", "admit", "retire")
        )

        def resident(data):
            return cl.Buffer(self.ctx, MF.READ_ONLY | MF.COPY_HOST_PTR, hostbuf=data)

        self.map = resident((GUEST / "map").read_bytes())
        self.code = resident(self.sites)
        self.kernel = resident((GUEST / "ram").read_bytes())
        self.app = resident((GUEST / "init").read_bytes())
        check(slots in (1, 4), "unexpected VM count")
        self.vm, self.ram, self.noise, self.log = (
            cl.Buffer(self.ctx, flags, slots * n)
            for flags, n in zip(
                (MF.READ_WRITE, MF.READ_WRITE, MF.READ_ONLY, MF.READ_WRITE),
                STATE_SIZES,
                strict=True,
            )
        )
        self.resident_bytes = sum(
            buf.size
            for buf in (
                self.code,
                self.map,
                self.kernel,
                self.app,
                self.vm,
                self.ram,
                self.noise,
                self.log,
            )
        )
        check(
            not self.q.properties & cl.command_queue_properties.OUT_OF_ORDER_EXEC_MODE_ENABLE,
            "in-order queue required",
        )

    def read(self, buf, n, transfers=None):
        host = np.empty(n, np.uint8)
        event = cl.enqueue_copy(self.q, host, buf, is_blocking=True)
        if transfers is not None:
            transfers.append(event)
        return host

    def place(self, ram, noise, slot, args, raw, uploads, *, stream_length=None):
        q = self.q
        length = len(raw) if stream_length is None else stream_length
        check(len(raw) in (0, length), "partial initial stream")
        page = image.archive_header(self.app.size, args, length, stream=stream_length is not None)
        start = image.MODULE + len(page) + self.app.size
        base = slot * image.RAM
        check(
            base + image.RAM <= ram.size and (slot + 1) * 1040 <= noise.size,
            "guest arena bounds",
        )
        cl.enqueue_fill_buffer(q, ram, np.uint32(0), base + image.MODULE, image.RAM - image.MODULE)
        cl.enqueue_copy(q, ram, self.kernel, dst_offset=base, byte_count=image.MODULE)
        # Only input boundaries cross the bus. No job or ELF bytes are
        # uploaded to the compiler. The guest writes its input arena itself.
        header = image.multiboot(start - image.MODULE + length)

        def send(target, offset, data):
            # Retain the events (and their host data) until the terminal fence.
            uploads.append(cl.enqueue_copy(q, target, data, dst_offset=offset, is_blocking=False))

        send(ram, base + image.MBI, header)
        send(ram, base + image.MODULE, page)
        cl.enqueue_copy(
            q,
            ram,
            self.app,
            dst_offset=base + image.MODULE + len(page),
            byte_count=self.app.size,
        )
        if raw:
            send(ram, base + start, raw)
        send(noise, slot * 1040, seed())
        return start

    def clean_boot(self, size):
        check(0 < size <= 1024 * 1036, "invalid clean boot length")
        t0 = perf_counter_ns()
        q = self.q
        state = tuple(cl.Buffer(self.ctx, MF.READ_WRITE, n) for n in STATE_SIZES)
        regs, ram, noise, log = state
        for buf in (regs, log):
            cl.enqueue_fill_buffer(q, buf, np.uint32(0), 0, buf.size)
        out = cl.Buffer(self.ctx, MF.READ_WRITE, 64)
        cl.enqueue_fill_buffer(q, out, np.uint8(0xA5), 0, out.size)
        uploads = []
        start = self.place(ram, noise, 0, ["relay"], bytes(size), uploads)
        for _ in range(48):
            last = self.boot(
                q,
                (1,),
                (1,),
                regs,
                ram,
                self.code,
                self.map,
                noise,
                out,
                np.uint32(0),
                log,
                self.app,
                np.uint32(SLICE),
            )
        q.flush()
        last.wait()
        words = self.read(regs, len(FIELDS) * 4).view("<u4")
        r = dict(zip(FIELDS, map(int, words), strict=True))
        limits = dict(line.split()[1:] for line in (GUEST / "limits.h").read_text().splitlines())
        check(
            r["user"] == r["boots"] == 1
            and not any(
                r[name]
                for name in (
                    "done",
                    "error",
                    "written",
                    "pending",
                    "schedule",
                    "turns",
                    "syscalls",
                    "dispatches",
                    "exit_seen",
                    "stage",
                    "flags",
                )
            )
            and limits["FPSCHEDULE"] == f"{r['pc']}u"
            and np.all(self.read(out, 64) == 0xA5),
            f"missing pristine scheduler entry: {r}",
        )
        print("boot to fpSchedule", size, r, (perf_counter_ns() - t0) / 1e6, "ms", flush=True)
        return CleanBoot(size, start, state, r["steps"])

    def islands(self):
        fixtures = [
            (["upper", "mask"], b"alpha 2026", 0, b"ALPHA ####"),
            (["unknown"], b"no output", 64, b""),
            (["relay"], b"beta\0binary", 0, b"beta\0binary"),
            (["relay"], b"not admitted", 0, b""),
        ]
        n, cap = len(fixtures), 64

        def alloc(size):
            return cl.Buffer(self.ctx, MF.READ_WRITE, size * n)

        regs, ram, noise, out, log = map(alloc, (1024, image.RAM, 1040, cap + 64, 1024))
        cl.enqueue_fill_buffer(self.q, regs, np.uint32(0), 0, regs.size)
        cl.enqueue_fill_buffer(self.q, out, np.uint8(0xA5), 0, out.size)
        uploads = []
        for i, (args, raw, _, _) in enumerate(fixtures):
            self.place(ram, noise, i, args, raw, uploads)
        # Corrupt the staged module's first RX byte in only the last VM.
        # The immutable executable, publisher evidence and tape stay intact.
        offset = (n - 1) * image.RAM + image.MODULE + 4096 + 4096
        cl.enqueue_fill_buffer(self.q, ram, np.uint8(0), offset, 1)
        for _ in range(48):
            last = self.boot(
                self.q,
                (n,),
                (n,),
                regs,
                ram,
                self.code,
                self.map,
                noise,
                out,
                np.uint32(cap),
                log,
                self.app,
                np.uint32(SLICE),
            )
        self.q.flush()
        last.wait()
        states = self.read(regs, regs.size).view("<u4").reshape(n, -1)
        replies = self.read(out, out.size).reshape(n, -1)
        for i, (_, _, status, expected) in enumerate(fixtures):
            r = dict(zip(FIELDS, map(int, states[i])))
            if i == n - 1:
                correct = r["error"] == 13 and not r["done"] and not r["syscalls"]
            else:
                correct = r["done"] and not r["error"] and r["status"] == status
            check(
                correct and r["boots"] == 1 and r["written"] == len(expected),
                f"wrong exit in VM {i}: {r}",
            )
            check(
                replies[i].tobytes() == expected.ljust(cap + 64, b"\xa5"),
                f"stray output from VM {i}",
            )
        print(f"{n} concurrent Form guests, private RAM and guarded replies matched")

    def reserve(self, batch):
        cap = len(batch.request)
        check(
            1 <= batch.jobs <= 1024
            and 1 <= batch.width <= 262144
            and batch.width * batch.jobs <= 1048576
            and cap == batch.jobs * 1036
            and 0 < batch.quantum <= 1024,
            "invalid request envelope",
        )
        check(
            drive.TILE == 1024
            and drive.PREFIX == 2048
            and batch.tiles == (batch.width + 1023) // 1024
            and batch.groups == batch.tiles * batch.jobs
            and batch.reply.nbytes == 16 * batch.groups + batch.jobs * (2048 + 4 * batch.width),
            "invalid compiler reply layout",
        )
        # Replace the standalone compiler upload buffer with the VM's
        # guarded stdout. Neither candidate arena is shared across jobs.
        batch.src = None
        if not batch.dst.flags & MF.READ_WRITE:
            batch.dst = cl.Buffer(self.ctx, MF.READ_WRITE, batch.reply.size)
        cl.enqueue_fill_buffer(self.q, batch.dst, np.uint8(0xA5), 0, batch.reply.size)

    def enqueue(self, batch, regs, ram, out, start):
        q = self.q
        admitted = self.admit(
            q,
            (LANES,),
            (LANES,),
            regs,
            ram,
            np.uint32(start),
            np.uint32(batch.jobs),
            out,
        )
        compiled = self.engine.compile(
            q,
            (LANES * batch.groups,),
            (LANES,),
            out,
            np.uint32(batch.width),
            np.uint32(drive.TILE),
            batch.dst,
        )
        last = self.retire(
            q,
            (LANES,),
            (LANES,),
            regs,
            batch.dst,
            *map(
                np.uint32,
                (
                    batch.groups,
                    batch.width,
                    batch.tiles,
                    drive.TILE,
                    batch.quantum,
                    batch.reply.size // 4,
                ),
            ),
        )
        return admitted, compiled, last

    def receive(self, batch, report):
        event = cl.enqueue_copy(self.q, batch.reply, batch.dst, is_blocking=True)
        self.check_reply(batch, report["flags"])
        return event

    @staticmethod
    def check_reply(batch, flags):
        # Call only after the device-to-host copy has completed.
        batch.status = batch.reply[: 16 * batch.groups].view("<u4").reshape(-1, 4)
        batch.objects = memoryview(batch.reply)[16 * batch.groups :]
        if flags != 2:
            check(not any(batch.objects), "failed batch retained object bytes")

    @staticmethod
    def verify(batch, result):
        check(
            result["done"]
            and not result["status"]
            and not result["error"]
            and result["flags"] == 2
            and result["boots"] == 1
            and result["schedule"] == 1
            and result["written"] == len(batch.request),
            f"uncommitted GPU batch: {result}",
        )
        batch.complete()
        begin = perf_counter_ns()
        # No reference data, job status or output from the device can select
        # the expected result. Compare every ELF and table word, unconditionally.
        result["cpu_compile_us"] = batch.reference(4) / 1000
        result["check_us"] = (perf_counter_ns() - begin) / 1000

    def submit(self, args, raw, batch=None, *, slices=48, clean=None):
        q = self.q
        t0 = perf_counter_ns()
        check(self.ram.size == image.RAM, "expected single guest")
        cap = len(batch.request) if batch is not None else max(32, len(raw))
        check(0 < cap <= 1024 * 1036 and 0 < slices <= 256, "invalid bounded launch")
        if batch is not None:
            self.reserve(batch)
        out = cl.Buffer(self.ctx, MF.READ_WRITE, cap + 64)
        cl.enqueue_fill_buffer(q, out, np.uint8(0xA5), 0, cap + 64)
        uploads, downloads, restores = [], [], []
        if clean is None:
            cl.enqueue_fill_buffer(q, self.vm, np.uint32(0), 0, self.vm.size)
            start = self.place(self.ram, self.noise, 0, args, raw, uploads)
        else:
            check(
                batch is not None and args == ["relay"] and cap == len(raw) == clean.size,
                "clean boot is bound to one relay length",
            )
            start = clean.start
            for dst, src in zip(
                (self.vm, self.ram, self.noise, self.log), clean.state, strict=True
            ):
                restores.append(cl.enqueue_copy(q, dst, src, byte_count=dst.size))
            uploads.append(cl.enqueue_copy(q, self.ram, raw, dst_offset=start, is_blocking=False))
        release = cl.UserEvent(self.ctx)
        events = []
        try:
            for i in range(slices):
                events.append(
                    self.boot(
                        q,
                        (1,),
                        (1,),
                        self.vm,
                        self.ram,
                        self.code,
                        self.map,
                        self.noise,
                        out,
                        np.uint32(cap),
                        self.log,
                        self.app,
                        np.uint32(SLICE),
                        wait_for=[release] if not i else None,
                    )
                )
            last = events[-1]
            if batch is not None:
                # All stages queued before release. No host-side status read,
                # conditional launch, reformatting or CPU retry in this chain.
                admitted, compiled, last = self.enqueue(batch, self.vm, self.ram, out, start)
        except BaseException:
            release.set_status(-1)
            raise
        q.flush()
        start_wall = perf_counter_ns()
        busy = process_time_ns()
        released = thread_time_ns()
        release.set_status(cl.command_execution_status.COMPLETE)
        release_cpu = thread_time_ns() - released
        q.flush()
        last.wait()
        service_cpu = thread_time_ns() - released
        service_process = process_time_ns() - busy
        chain_wall = perf_counter_ns() - start_wall
        status = self.read(self.vm, len(FIELDS) * 4, downloads).view("<u4")
        report = dict(zip(FIELDS, map(int, status), strict=True))
        if batch is not None:
            events.extend((admitted, compiled, last))
        report.update(timing.profile(stamps(events), slices, chain_wall))
        report["upload_us"] = sum(timing.durations(stamps(uploads))) / 1000
        report["restore_us"] = sum(timing.durations(stamps(restores))) / 1000
        report["release_us"] = release_cpu / 1000
        report["submit_thread_us"] = service_cpu / 1000
        report["process_us"] = service_process / 1000
        report["buffers"] = (
            self.resident_bytes + out.size + (batch.dst.size if batch is not None else 0)
        )
        if clean is not None:
            report["buffers"] += sum(b.size for b in clean.state)
            report["resumed_steps"] = report["steps"] - clean.steps
        report["trace_text"] = (
            self.read(self.log, min(report["trace"], 1024), downloads).tobytes()
            if report["trace"]
            else b""
        )
        guard = np.empty(64, np.uint8)
        downloads.append(cl.enqueue_copy(q, guard, out, src_offset=cap, is_blocking=True))
        check(np.all(guard == 0xA5), "output guard overwritten")
        if batch is not None:
            downloads.append(self.receive(batch, report))
        report["download_us"] = sum(timing.durations(stamps(downloads))) / 1000
        report["wall_us"] = (perf_counter_ns() - t0) / 1000
        check(
            report["restore_us"] + report["upload_us"] + report["device_us"] + report["download_us"]
            <= report["wall_us"],
            f"OpenCL event time exceeds enclosing wall: {report}",
        )
        if not report["done"] or report["error"]:
            pc = report["pc"]
            report["ip"] = hex(int.from_bytes(self.sites[16 * pc + 4 : 16 * pc + 8], "little"))
        return report, out

    def guest(self, args, raw, expected, status=0):
        result, out = self.submit(args, raw)
        check(
            result["done"]
            and not result["error"]
            and result["status"] == status
            and result["boots"] == 1
            and result["traps"]
            and result["syscalls"]
            and result["exit_seen"]
            and not result["stage"]
            and result["written"] == len(expected),
            f"guest failed: {result}",
        )
        if expected:
            check(self.read(out, len(expected)).tobytes() == expected, "guest output mismatch")
        return result

    def compile(self, batch, **options):
        cpu = compare.cpu_ms()
        started = perf_counter_ns()
        result, _ = self.submit(["relay"], batch.request, batch, **options)
        self.verify(batch, result)
        result["checked_us"] = (perf_counter_ns() - started) / 1000
        result["checked_cpu_us"] = (compare.cpu_ms() - cpu) * 1000
        return result


def verify_guests(vm):
    count = 4096 + 8 * 8 * 32 * 8
    source = cl.Buffer(vm.ctx, MF.READ_ONLY | MF.COPY_HOST_PTR, hostbuf=bytes(range(256)) * 16)
    arena = cl.Buffer(vm.ctx, MF.READ_WRITE, count * 2 * (4160 + 1024))
    errors = cl.Buffer(vm.ctx, MF.READ_WRITE, count * 4)
    for buf in (arena, errors):
        cl.enqueue_fill_buffer(vm.q, buf, np.uint8(0xA5), 0, buf.size)
    test = cl.Kernel(vm.boot.program, "check_frames")
    test(vm.q, (count,), (64,), source, arena, errors)
    check(not np.any(vm.read(errors, errors.size)), "native stdout differed from byte interpreter")
    print(count, "frame copies and edge states matched", flush=True)
    pipeline = vm.guest(["upper", "mask"], b"hello 12\n", b"HELLO ##\n")
    print("guest", pipeline, flush=True)
    check(
        all(pipeline[key] for key in ("schedule", "turns", "dispatches", "faults")),
        "missing guest scheduling or demand page fault",
    )
    vm.guest(["call", "3:counter"], b"++?-7-!x\n", b"1221760?\n")
    vm.guest(["2:first", "lower"], b"ABCD\nEFGH\n", b"abcd\n")
    vm.guest(["relay"], b"", b"")
    binary = bytes(range(256)) * 256 + b"\0"
    vm.guest(["relay"], binary, binary)
    vm.guest(["unknown"], b"ignored", b"", 64)
    print("guest pipeline, service, weighted actors, empty/binary relay and refusal passed")


def verify_handoff(vm):
    batch = drive.Batch(vm.engine, [cases.source("i")], 65)
    original = batch.request
    for args, raw, options, expected in [
        (["unknown"], original, {}, {"status": 64, "done": 1}),
        (["relay"], original[:-1], {}, {"written": len(original) - 1, "done": 1}),
        (["upper"], original, {}, {"written": len(original), "done": 1, "status": 0}),
        (["relay"], original + b"X", {}, {"error": 7, "written": len(original)}),
        (["relay"], original, {"slices": 1}, {"done": 0, "error": 0, "steps": SLICE}),
    ]:
        result, _ = vm.submit(args, raw, batch, **options)
        check(
            not result["flags"] and all(result[k] == v for k, v in expected.items()),
            f"wrong handoff refusal: {result}",
        )
    for fuel, quantum, expected in [(0, 64, (5, 0, 0, 0)), (33, 16, (5, 33, 0, 3))]:
        trial = drive.Batch(vm.engine, [cases.source("i")], 65, fuel, quantum)
        result, _ = vm.submit(["relay"], trial.request, trial)
        check(result["flags"] == 1 and tuple(trial.status[0]) == expected, "bad fuel rollback")
    vm.compile(drive.Batch(vm.engine, [cases.source("i")], 65, quantum=1))
    tail = drive.Batch(vm.engine, [cases.source("i"), cases.source("1023-i")], 1025)
    result, _ = vm.submit(["relay"], tail.request, tail)
    check(
        result["flags"] == 1 and list(tail.status[:, 0]) == [0, 0, 0, 4],
        f"late fault lost: {result}",
    )
    print("handoff refusals, fuel, tail overflow and atomic rollback passed")


def verify_compiler(vm):
    valid = list(cases.valid(1025))
    batch = drive.Batch(vm.engine, [s for s, _ in valid], 1025, quantum=79)
    print("valid", vm.compile(batch), flush=True)
    for i, (_, expected) in enumerate(valid):
        check(
            batch.objects[i * batch.stride + drive.PREFIX : (i + 1) * batch.stride] == expected,
            "table mismatch",
        )
    invalid = list(cases.invalid())
    bad = drive.Batch(vm.engine, invalid, 65)
    result, _ = vm.submit(["relay"], bad.request, bad)
    check(
        result["flags"] == 1 and np.isin(bad.status[:, 0], (1, 2, 4)).all(),
        "unsupported Rust admitted",
    )
    cube = drive.Batch(vm.engine, [drive.palette()], 262144)
    print("palette", vm.compile(cube), len(cube.objects), "identical ELF bytes", flush=True)
    for offset in (0, 768, -1):
        cube.objects[offset] ^= 1
        try:
            cube.reference(1)
        except ValueError as exc:
            check("mismatch" in str(exc), "missing CPU comparison")
        else:
            raise RuntimeError("accepted changed ELF")
        cube.objects[offset] ^= 1
    try:
        cube.reference(0)
    except ValueError as exc:
        check("CPU reference refused" in str(exc), "wrong CPU refusal")
    else:
        raise RuntimeError("accepted absent CPU comparison")
    print(f"{len(valid)} valid, {len(invalid)} rejected, mutations and CPU refusal passed")


def verify_capacity(vm):
    for jobs, width in ((1023, 1025), (1024, 1024)):
        full = drive.Batch(vm.engine, [cases.source(f"i+{i}") for i in range(jobs)], width)
        print("capacity", jobs, width, vm.compile(full), flush=True)
    vm.islands()


def workload(vm, jobs):
    check(jobs in (1, 256, 1024), "invalid benchmark workload")
    n = 262144 if jobs == 1 else 1024
    source = drive.palette()
    return drive.Batch(
        vm.engine,
        [source]
        if jobs == 1
        else [
            source.replace(b"color", f"c{i}".encode()).replace(b"77 * r", f"{77 + i} * r".encode())
            for i in range(jobs)
        ],
        n,
    )


def cohort(vm, jobs):
    # Four private restores of one public template. One workgroup runs
    # the guests together. Compiler chains and CPU checks remain ordered.
    n = 4
    batches = [workload(vm, jobs) for _ in range(n)]
    size = len(batches[0].request)
    clean = vm.clean_boot(size)
    state = vm.vm, vm.ram, vm.noise, vm.log
    check(
        all(dst.size == n * src.size for dst, src in zip(state, clean.state, strict=True)),
        "wrong pool allocation",
    )
    # Boot expects cap+64 bytes per slot. Round the stride, never the
    # admitted request length. Check the entire unused tail including padding.
    stride = ((size + 64 + 1023) // 1024) * 1024
    out = cl.Buffer(vm.ctx, MF.READ_WRITE, n * stride)
    regions = [
        tuple(
            buf.get_sub_region(i * span, span)
            for buf, span in ((vm.vm, 1024), (vm.ram, image.RAM), (out, stride))
        )
        for i in range(n)
    ]
    original = batches[0].request
    bad = drive.Batch(
        vm.engine, [cases.source(f"{batches[0].width - 2}-i")], batches[0].width
    ).request
    q = vm.q
    for trial in range(-1, 4):
        # Negative control outside timing: three distinct good requests and
        # a fault in the middle VM. Subsequent timed inputs match CPU trials.
        for slot, batch in enumerate(batches):
            batch.request = original
            if trial < 0:
                batch.request = original.replace(b"29 * b", f"{29 + slot} * b".encode(), 1)
                if slot == 1:
                    batch.request = original[:-1036] + bad
        cpu = compare.cpu_ms()
        started = perf_counter_ns()
        uploads = []
        cl.enqueue_fill_buffer(q, out, np.uint8(0xA5), 0, out.size)
        for i, batch in enumerate(batches):
            vm.reserve(batch)
            check(len(batch.request) == clean.size, "wrong cohort request length")
            for dst, src in zip(state, clean.state, strict=True):
                cl.enqueue_copy(q, dst, src, byte_count=src.size, dst_offset=i * src.size)
            uploads.append(
                cl.enqueue_copy(
                    q,
                    vm.ram,
                    batch.request,
                    dst_offset=i * image.RAM + clean.start,
                    is_blocking=False,
                )
            )
        release = cl.UserEvent(vm.ctx)
        try:
            for step in range(128):
                vm.boot(
                    q,
                    (n,),
                    (n,),
                    vm.vm,
                    vm.ram,
                    vm.code,
                    vm.map,
                    vm.noise,
                    out,
                    np.uint32(stride - 64),
                    vm.log,
                    vm.app,
                    np.uint32(SLICE),
                    wait_for=[release] if not step else None,
                )
            for batch, (regs, ram, stream) in zip(batches, regions, strict=True):
                _, _, last = vm.enqueue(batch, regs, ram, stream, clean.start)
        except BaseException:
            release.set_status(-1)
            raise
        q.flush()
        release.set_status(cl.command_execution_status.COMPLETE)
        q.flush()
        last.wait()
        reports = vm.read(vm.vm, vm.vm.size).view("<u4").reshape(n, -1)
        for i, batch in enumerate(batches):
            guard = np.empty(stride - size, np.uint8)
            cl.enqueue_copy(q, guard, out, src_offset=i * stride + size, is_blocking=True)
            check(np.all(guard == 0xA5), "cohort output overrun")
            report = dict(zip(FIELDS, map(int, reports[i])))
            vm.receive(batch, report)
            if trial < 0 and i == 1:
                check(
                    report["flags"] == 1
                    and batch.status[-1, 0] == 4
                    and not np.any(batch.status[:-1, 0]),
                    "wrong neighboring VM refusal",
                )
            else:
                vm.verify(batch, report)
        elapsed = (perf_counter_ns() - started) / 1e6
        used = compare.cpu_ms() - cpu
        if trial >= 0:
            for batch in batches:
                compare.verify(jobs, batch.objects)
            buffers = (
                vm.resident_bytes + sum(STATE_SIZES) + out.size + sum(b.dst.size for b in batches)
            )
            print(
                json.dumps(
                    {
                        "jobs": jobs,
                        "parallel": n,
                        "trial": trial,
                        "wall_ms": elapsed,
                        "cpu_ms": used,
                        "buffers": buffers,
                    }
                ),
                flush=True,
            )
        else:
            print("three independent verified streams and one erased neighbor", flush=True)


def exercise_restore(vm, batch):
    original = batch.request
    full = vm.compile(batch, slices=128)
    compare.verify(batch.jobs, batch.objects)
    clean = vm.clean_boot(len(original))
    try:
        vm.submit(["relay"], original[:-1], batch, clean=clean)
    except ValueError as exc:
        check("relay length" in str(exc), "wrong restore length rejection")
    else:
        raise ValueError("restored the wrong input shape")
    # Use the exact same arenas, not three allocations: changed success,
    # final-entry failure with full erasure, then the original valid batches.
    batch.request = original.replace(b"29 * b", b"25 * b", 1)
    check(batch.request != original, "missing restore variation")
    vm.compile(batch, clean=clean, slices=128)
    check(image.digest(batch.objects) != compare.ANSWERS[batch.jobs][1], "reused stale answer")
    bad = drive.Batch(vm.engine, [cases.source(f"{batch.width - 2}-i")], batch.width)
    batch.request = original[:-1036] + bad.request
    result, _ = vm.submit(["relay"], batch.request, batch, clean=clean, slices=128)
    check(
        result["flags"] == 1 and batch.status[-1, 0] == 4 and not np.any(batch.status[:-1, 0]),
        "missing restored tail rollback",
    )
    batch.request = original
    return clean, full


def bench(vm, jobs, *, restore=False):
    batch = workload(vm, jobs)
    n = batch.width
    clean = None
    if restore:
        clean, full = exercise_restore(vm, batch)
    samples = []
    for trial in range(4):
        result = vm.compile(batch, slices=128, clean=clean)
        compare.verify(jobs, batch.objects)
        if restore:
            for key in (
                "steps",
                "traps",
                "syscalls",
                "faults",
                "schedule",
                "turns",
                "dispatches",
                "trace_text",
            ):
                check(result[key] == full[key], f"restored guest changed {key}")
        samples.append(result)
        print(jobs, n, "warmup" if trial == 0 else f"trial {trial}", result, flush=True)
    print(
        jobs,
        n,
        "warm medians",
        {
            key: median(s[key] for s in samples[1:])
            for key in (
                "device_us",
                "chain_wall_us",
                "os_us",
                "max_slice_us",
                "compile_us",
                "handoff_us",
                "upload_us",
                "restore_us",
                "download_us",
                "wall_us",
                "cpu_compile_us",
                "check_us",
                "checked_us",
                "checked_cpu_us",
                "release_us",
                "submit_thread_us",
                "process_us",
                "steps",
                "slices",
                "written",
                "buffers",
            )
        },
        flush=True,
    )


def main():
    mode, width = sys.argv[1], int(sys.argv[2])
    vm = Appliance(4 if mode == "warp-cohort" else 1)
    if mode == "smoke":
        print(vm.guest(["upper", "mask"], b"hello 12\n", b"HELLO ##\n"))
    elif mode == "verify-guests":
        verify_guests(vm)
    elif mode == "verify-handoff":
        verify_handoff(vm)
    elif mode == "verify-compiler":
        verify_compiler(vm)
    elif mode == "verify-capacity":
        verify_capacity(vm)
    elif mode in ("warp-bench", "warp-restore"):
        bench(vm, width, restore=mode == "warp-restore")
    elif mode == "warp-cohort":
        cohort(vm, width)
    elif mode == "warp-pairs":
        import pairs

        pairs.device(lambda count: workload(vm, count))
    elif mode == "warp-batch":
        check(not sys.stdout.isatty(), "redirect the object output")
        raw = sys.stdin.buffer.read(1024 * 1025 + 1)
        sources = raw.removesuffix(b"\0").split(b"\0", 1024)
        check(
            len(sources) <= 1024 and all(0 < len(x) <= 1024 for x in sources),
            "invalid Rust batch",
        )
        batch = drive.Batch(vm.engine, sources, width)
        vm.compile(batch, slices=128)
        sys.stdout.buffer.write(batch.objects)
    else:
        raise ValueError("unknown mode")


if __name__ == "__main__":
    main()
