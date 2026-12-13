#!/usr/bin/env python3
"""Prepare pinned implementation sources and run all available rows on one core."""

import hashlib
import os
import re
import shutil
import statistics
import subprocess as sp
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from lev_history import History, LOG
REV = "48fce55eef1aab3d88cbc969ae0824d6fca31fcc"
if len(sys.argv) < 4:
    sys.exit("usage: compare.py LANGUAGES_CHECKOUT TOOLS_DIRECTORY CPU [ROW ...]")
RUST_BINARY = os.environ.get("LEV_RUST_BINARY")
if RUST_BINARY:
    RUST_BINARY = Path(RUST_BINARY).resolve(strict=True)
ROOT = Path(sys.argv[1]).resolve()
TOOLS = Path(sys.argv[2]).resolve()
CPU = sys.argv[3]
selected = set(sys.argv[4:])
RUST = "Rust (edlib)"
if "Rust" in selected:
    selected.remove("Rust")
    selected.add(RUST)
if sp.check_output(["git", "-C", ROOT, "rev-parse", "HEAD"], text=True).strip() != REV:
    sys.exit("wrong languages revision")
SRC = ROOT / "levenshtein"
fixture = (SRC / "levenshtein-words.txt").read_bytes()
if (
    hashlib.sha256(fixture).hexdigest()
    != "d56994d755a1c7f7e89a6a35994c58b448ea664e822fb8c81b30d7a7a34967cb"
):
    sys.exit("unexpected input bytes")
words = sorted(fixture.decode("ascii").split(), key=len)
history = History('matrix', SRC / 'levenshtein-words.txt', CPU)
scratch = tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR"))
work = Path(scratch.name)
os.chdir(work)
Path("words").write_text("\n".join(words) + "\n")
pin = ["taskset", "-c", CPU]
container = [
    "docker",
    "run",
    "--pull=never",
    "--rm",
    "--network=none",
    "--cpuset-cpus",
    CPU,
    "--user",
    f"{os.getuid()}:{os.getgid()}",
    "-v",
    f"{work}:/src:ro",
    "form-lev-tools:24.04",
]
failed = []
skipped = {"Blood": "no public compiler found"}
timings = {}


def run(*args):
    sp.run(args, check=True)


def time_row(name, cmd, csv=False, units_per_ms=1, count=3):
    if selected and name not in selected:
        return
    print(name, flush=True)
    try:

        def output():
            return sp.check_output(cmd, text=True, timeout=180).strip()

        if csv:
            rows = [output().split(",") for _ in range(3)]
            if not all(len(r) == 6 and int(r[-2]) == 1 for r in rows):
                raise ValueError(rows)
        else:
            rows = [line.split() for line in output().splitlines()]
            if len(rows) != count + 1 or not all(len(r) == 2 for r in rows):
                raise ValueError(rows)
        if not all(int(r[-1]) == 554324 for r in rows):
            raise ValueError(rows)
        samples = [float(r[0]) / units_per_ms for r in rows[-count:]]
        timings[name] = statistics.median(samples)
        origin = ({"validation": "pairwise DP and checksum 554324", "crate": "rust-edlib 0.7.1", "api": "distance_with_hint(max_len)",
                   "compiler": sp.check_output(["rustc", "--version"], text=True).strip()}
                  if name == RUST else {"validation": "checksum 554324", "upstream": REV})
        if name == RUST and RUST_BINARY:
            origin.pop("compiler", None)
            origin["prebuilt_sha256"] = hashlib.sha256(RUST_BINARY.read_bytes()).hexdigest()
        if name == "Zig AVX2 Myers":
            origin = {"validation": "pairwise DP and checksum 554324",
                      "compiler": sp.check_output([TOOLS / "ziglang/zig", "version"], text=True).strip(),
                      "driver": "vectors.cpp"}
        history.record(name, median_ms=timings[name], samples_ms=samples, n=len(samples),
                       proof="not end-to-end verified", **origin)
        print(f"{name}: {statistics.median(samples):.3f} ms {samples}", flush=True)
    except (OSError, sp.SubprocessError, AssertionError, ValueError) as exc:
        if (
            name == "ASM AVX-512"
            and isinstance(exc, sp.CalledProcessError)
            and exc.returncode == 77
        ):
            skipped[name] = "AVX-512F unavailable"
            return
        print(str(exc)[:200], file=sys.stderr)
        history.record(name, status='failed', error=type(exc).__name__)
        failed.append(name)


def adapt(lang, path, marker):
    body, sep, _ = (SRC / path).read_text().partition(marker)
    if not sep:
        raise ValueError(path)
    return body + "\n" + (HERE / f"timer.{lang}").read_text()


shutil.copy(HERE / "timer.py", ".")
shutil.copy(SRC / "py/levenshtein.py", ".")
shutil.copy(HERE / "timer.rb", ".")
shutil.copy(SRC / "ruby/levenshtein.rb", ".")
Path("timer.js").write_text(adapt("js", "js/code.js", "function main("))
Path("timer.php").write_text(adapt("php", "php/code.php", "function main("))
Path("timer.go").write_text(
    adapt("go", "go/code.go", "func main(").replace('"os"', '"os"\n    "time"')
)
# Use the existing buffer fallback on GNUstep, which lacks CoreFoundation.
objc = adapt("m", "objc/levenshtein.m", "NSInteger* distances(")
Path("timer.m").write_text(re.sub(r"CFStringGetCharactersPtr\(.*?;", "NULL;", objc))
shutil.copy(HERE / "timer.zig", ".")
shutil.copy(SRC / "zig/levenshtein.zig", ".")
bun = TOOLS / "node_modules/@oven/bun-linux-x64/bin/bun"
run(bun, "build", "--compile", "timer.js", "--outfile", "bun-run")
run(
    TOOLS / "ziglang/zig",
    "build-exe",
    "timer.zig",
    "-O",
    "ReleaseFast",
    "-lc",
    "-femit-bin=zig-run",
)
run(
    "gcc",
    "-O3",
    "-I",
    ROOT / "lib/c",
    SRC / "c/levenshtein.c",
    SRC / "c/run.c",
    ROOT / "lib/c/benchmark.c",
    "-lm",
    "-o",
    "c-run",
)
run(
    "swiftc",
    "-O",
    "-parse-as-library",
    SRC / "swift/levenshtein.swift",
    SRC / "swift/run.swift",
    ROOT / "lib/swift/benchmark.swift",
    "-o",
    "swift-run",
)
if not selected or selected.intersection({"LLVM IR", "ASM AVX-512", "Zig AVX2 Myers"}):
    run(TOOLS / "ziglang/zig", "build-obj", "-O", "ReleaseFast", "-mcpu=x86_64_v3",
        "-femit-bin=zig_simd.o", HERE / "zig_simd.zig")
    run("clang", "-mavx2", "-O3", "-c", HERE / "myers.ll", "-o", "myers.o")
    run("gcc", "-DTEST_NARROW", "-c", HERE / "wide.S", "-o", "narrow.o")
    run("gcc", "-O3", "-c", SRC / "c/levenshtein.c", "-o", "ref.o")
    run(
        "g++",
        "-O3",
        "-std=c++20",
        "-mavx2",
        "-mpopcnt",
        HERE / "vectors.cpp",
        HERE / "wide.S",
        "zig_simd.o",
        "myers.o",
        "narrow.o",
        "ref.o",
        "-o",
        "vectors",
    )
    time_row("Zig AVX2 Myers", pin + ["./vectors", "zig"] + words)
    time_row("LLVM IR", pin + ["./vectors", "llvm"] + words)
    time_row("ASM AVX-512", pin + ["./vectors", "wide"] + words)
if not selected or selected.intersection({"Mk scalar", "Mk SIMD"}):
    mk = TOOLS / "mk-0.12.0-x86_64-linux/bin/mk"
    shutil.copy(HERE / "distance.mk", ".")
    run(mk, "build", "-release", "-cpu", "native", "-o", "mk-run", "distance.mk")
    for label, mode in [("Mk scalar", "scalar"), ("Mk SIMD", "packed")]:
        time_row(label, pin + ["./mk-run", mode] + words, units_per_ms=1_000_000)
for name, exe in [
    ("C", "./c-run"),
    ("Swift", "./swift-run"),
]:
    time_row(name, pin + [exe, "1", "1", "words"], csv=True)
time_row("Zig", pin + ["./zig-run"] + words)
for name, cmd in [
    ("Node", ["node", "timer.js"]),
    ("Deno", ["deno", "run", "timer.js"]),
    ("Bun", [bun, "timer.js"]),
    ("Bun compiled", ["./bun-run"]),
]:
    time_row(name, pin + cmd + words)
time_row("Go", container + ["go", "run", "/src/timer.go"] + words)
time_row(
    "ObjC",
    container
    + [
        "bash",
        "-ec",
        'gcc -I/usr/include/GNUstep -fconstant-string-class=NSConstantString -fobjc-exceptions -std=gnu11 -O3 /src/timer.m -o objc -lgnustep-base -lobjc; ./objc "$@"',
        "objc",
    ]
    + words,
)
time_row(
    "PHP", container + ["php", "-d", "opcache.enable_cli=0", "/src/timer.php"] + words
)
time_row(
    "PHP JIT",
    container
    + [
        "php",
        "-d",
        "opcache.enable_cli=1",
        "-d",
        "opcache.jit_buffer_size=64M",
        "-d",
        "opcache.jit=tracing",
        "-d",
        "opcache.file_update_protection=0",
        "/src/timer.php",
    ]
    + words,
)
time_row("Python", pin + ["python3", "timer.py"] + words)
time_row("Ruby", container + ["ruby", "/src/timer.rb"] + words)
# Keep the fastest contenders close in time. The executable measures only
# distance computation, not file parsing, validation, or process startup.
if not selected or RUST in selected:
    # Keep compilation outside timing; use only the independent public scorer.
    if RUST_BINARY:
        executable = RUST_BINARY
    else:
        target = work / "public-target"
        sp.run(
            [os.environ.get("CARGO", "cargo"), "build", "--release", "--locked",
             "--manifest-path", HERE / "rust-public/Cargo.toml", "--target-dir", target],
            env=dict(os.environ, RUSTFLAGS="-C target-cpu=native"), check=True,
        )
        executable = target / "release/rust-public-lev"
    time_row(RUST, pin + [executable, "words", "rust-edlib-hint"], count=33)
if not selected or "Form" in selected:
    result = sp.check_output(pin + [HERE.parent / "run.sh", work / "words"], text=True,
                             env=dict(os.environ, LEV_PARENT_RUN=history.run_id, LEV_HISTORY=str(LOG)))
    print(result)
    if "72 words, 2556 pairs, sum 554324" not in result:
        sys.exit("unexpected Form result")
    native_rows = re.findall(r"^(.+?) median ([0-9.]+) ms", result, re.MULTILINE)
    for label, ms in native_rows:
        timings[label] = float(ms)
    if len(native_rows) != 8 or (not selected and len(timings) + len(skipped) != 28):
        failed.append("incomplete matrix")
print("| Implementation | Median ms |\n|---|---:|")
for name in sorted(timings, key=timings.get):
    print(f"| {name} | {timings[name]:.3f} |")
for name, reason in skipped.items():
    if not selected or name in selected:
        history.record(name, status='skipped', reason=reason)
        print(f"| {name} | not timed: {reason} |")
failed.extend(selected - timings.keys() - skipped.keys() - {"Form"})
if failed:
    sys.exit("failed: " + ", ".join(failed))
