# /// script
# requires-python = ">=3.11"
# dependencies = ["modal==1.6.2", "numpy==2.5.5"]
# ///
"""Read-only Modal quote by default. No deployment, background apps or retries."""

import argparse
import json
import sys
import tempfile
from decimal import Decimal
from pathlib import Path
from time import perf_counter

import modal

HERE = Path(__file__).resolve().parent
# Do not mount the checkout, compiler, git metadata, caches, credentials, etc.
FILES = (
    "mail.h",
    "stream.py",
    "bench.py",
    "cases.py",
    "devices.py",
    "resident.py",
    "test_resident.py",
    "resident.h",
    "schedule.h",
    "conventional.c",
)
TARGETS = {"CPU": None, "RTX-PRO-6000": "rtx6000", "L4": "l4", "H200": "h200"}
STARTUP, TIMEOUT, IDLE = 60, 180, 2


def quote(rates, targets):
    def get(key):
        rate = Decimal(str(rates[key]))
        if not rate.is_finite() or rate <= 0:
            raise ValueError(f"invalid rate: {key}")
        return rate

    plan = {}
    if not targets or len(set(targets)) != len(targets):
        raise ValueError("choose distinct workers")
    for name in targets:
        gpu = TARGETS[name]
        cores, ram = (2, 6) if gpu else (16, 8)
        hourly = cores * get("cpu_hour_cost") + ram * get("mem_gib_hour_cost")
        if gpu:
            hourly += get("gpu_hour_cost_" + gpu)
        plan[name] = {"cores": cores, "gib": ram, "hourly_usd": float(hourly)}
    return plan


def estimate(plan, seconds):
    return sum(Decimal(str(t["hourly_usd"])) * seconds / 3600 for t in plan.values())


def worker(packet, name, actors, rounds):
    # Fully self-contained Modal closure. The small, locally checked packet
    # supplies the transitions, lowered arithmetic and three public fixtures.
    import sys
    import tempfile
    from pathlib import Path
    from time import perf_counter

    start = perf_counter()
    sys.path.insert(0, "/opt/warp")
    from bench import CPU, CUDA, compiler_source, measure

    src = compiler_source(packet[0])
    with tempfile.TemporaryDirectory() as path:
        engine = CPU(src, Path(path), 16) if name == "CPU" else CUDA(src)
        if name != "CPU":
            actual = engine.info["processor"].upper()
            if name.replace("-", " ") not in actual:
                raise RuntimeError(f"wrong GPU: {actual}")
        report = measure(packet, [engine], rounds, actors)
    report["worker_seconds"] = perf_counter() - start
    return report


def prepare(name, settings):
    app = modal.App("form-warp-bench", include_source=False)
    image = modal.Image.debian_slim(python_version="3.12").pip_install("numpy==2.5.5")
    if name == "CPU":
        image = image.apt_install("gcc", "libc6-dev", "liblz4-dev", "libzstd-dev")
    else:
        image = image.pip_install(
            "cuda-bindings==13.5.1", "nvidia-cuda-nvrtc-cu12==12.9.86"
        )
    for f in FILES:
        image = image.add_local_file(HERE / f, "/opt/warp/" + f)
    cores, mem = settings["cores"], settings["gib"] * 1024
    fn = app.function(
        name="warp_" + name.lower().replace("-", "_"),
        image=image,
        cpu=(cores, cores),
        memory=(mem, mem),
        gpu=None if name == "CPU" else name,
        retries=0,
        max_containers=1,
        single_use_containers=True,
        min_containers=0,
        buffer_containers=0,
        scaledown_window=IDLE,
        startup_timeout=STARTUP,
        timeout=TIMEOUT,
        serialized=True,
        block_network=True,
        restrict_modal_access=True,
    )(worker)
    return app, fn


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--targets", nargs="+", choices=TARGETS, default=list(TARGETS))
    ap.add_argument(
        "--actors", type=int, choices=(65536, 131072, 262144), default=131072
    )
    ap.add_argument("--rounds", type=int, choices=(7, 11), default=11)
    ap.add_argument(
        "--run", action="store_true", help="explicitly request billable Functions"
    )
    ap.add_argument(
        "--max-estimate-usd",
        type=Decimal,
        help="required with --run, not an invoice cap",
    )
    args = ap.parse_args()
    if args.run != (args.max_estimate_usd is not None):
        ap.error("paid run requires both --run and --max-estimate-usd")
    if args.run and (
        not args.max_estimate_usd.is_finite() or not 0 < args.max_estimate_usd <= 1
    ):
        ap.error("expected a finite positive estimate ceiling of at most $1")
    billing = modal.Workspace.from_context().billing
    plan = quote(billing.rates(), args.targets)
    budget = estimate(plan, STARTUP + TIMEOUT + IDLE)
    print(
        json.dumps(
            {
                "quote_only": not args.run,
                "workers": plan,
                "execution_usd": float(estimate(plan, TIMEOUT)),
                "with_startup_and_idle_usd": round(float(budget), 6),
                "not_included": "image builds, unexpected restarts, egress, tax, billing delays",
            }
        ),
        file=sys.stderr if args.run else sys.stdout,
        flush=True,
    )
    jobs = {name: prepare(name, settings) for name, settings in plan.items()}
    if not args.run:
        return
    if budget > args.max_estimate_usd:
        ap.error("rate estimate above limit")
    from build import resident_inputs

    with tempfile.TemporaryDirectory(prefix="warp-inputs-") as path:
        packet = resident_inputs(Path(path))
    if quote(billing.rates(), args.targets) != plan:
        ap.error("rates changed during verification")
    for name, (app, fn) in jobs.items():
        start = perf_counter()
        with app.run(detach=False):
            result = fn.remote(packet, name, args.actors, args.rounds)
        result.update(
            target=name, plan=plan[name], client_seconds=perf_counter() - start
        )
        print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
