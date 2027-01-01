# /// script
# requires-python = ">=3.12"
# dependencies = ["modal==1.6.2", "numpy==2.5.5", "cuda-bindings==13.5.1", "nvidia-cuda-nvrtc-cu12==12.9.86"]
# ///
"""Offline by default. Paid use: one attached RTX PRO 6000, no retries or deployments."""

import argparse
import json
import os
import sys
import tempfile
from datetime import UTC, datetime
from decimal import Decimal
from pathlib import Path
from time import monotonic_ns

import modal

from fixtures import ORACLE, inputs, reference, verify
from link import HERE, build, digest, require
from sequence import chain_inputs, chain_reference
from window import WINDOWS

GPU = "RTX-PRO-6000"
APP = "form-warp-rtx-tenant"
STARTUP, TIMEOUT, IDLE = 60, 180, 2
FILES = ("blackwell.py", "window.py")


def quote(rates):
    def price(key):
        p = Decimal(str(rates[key]))
        require(p.is_finite() and p > 0, f"invalid price for {key}")
        return p

    hourly = (
        price("gpu_hour_cost_rtx6000")
        + 2 * price("cpu_hour_cost")
        + 6 * price("mem_gib_hour_cost")
    )
    egress = price("egress_gib_cost")
    # Conservative 256 MiB allowance even though only timings and digests return.
    require(sum(w.output for w in WINDOWS) <= 128 << 20, "unexpected return traffic")
    budget = hourly * (STARTUP + TIMEOUT + IDLE) / 3600 + egress / 4
    return {
        "gpu": GPU,
        "hourly_usd": str(hourly),
        "egress_usd_gib": str(egress),
        "estimate_usd": str(budget),
        "seconds": [STARTUP, TIMEOUT, IDLE],
    }


def guard(plan, ceiling):
    require(
        ceiling.is_finite() and 0 < ceiling <= Decimal("0.30"),
        "invalid run estimate limit",
    )
    require(
        Decimal(plan["estimate_usd"]) <= ceiling, "quote exceeds run estimate limit"
    )


def claim(root):
    # Concurrent calls cannot take the same slot. Failed calls count, too.
    require(
        root.resolve().parent == Path(os.environ["JCODE_SCRATCH_DIR"]).resolve()
        and root.is_dir()
        and not root.is_symlink()
        and root.stat().st_mode & 0o077 == 0,
        "use an existing private campaign directory in JCODE_SCRATCH_DIR",
    )
    for i in range(1, 5):
        attempt = root / f"attempt-{i}"
        try:
            attempt.mkdir(mode=0o700)
        except FileExistsError:
            continue
        return attempt
    raise ValueError("four-attempt research cap reached")


def worker(code, packets, chain):
    import sys
    from hashlib import sha256
    from time import monotonic_ns

    start = monotonic_ns()
    sys.path.insert(0, "/opt/rtx")
    if chain:
        from chain import run
    else:
        from blackwell import run

    device, samples = run(code, packets)
    # The restricted worker cannot create provider blobs. Compact only after
    # every timed graph and device comparison, never per tenant or per graph.
    end = monotonic_ns()
    replies = [(rows, sha256(image).hexdigest()) for rows, image in samples]
    return device, replies, end - start, monotonic_ns() - end


def job(files):
    app = modal.App(APP, tags={"experiment": APP}, include_source=False)
    image = modal.Image.debian_slim(python_version="3.12").pip_install(
        "cuda-bindings==13.5.1"
    )
    for name in files:
        image = image.add_local_file(HERE / name, "/opt/rtx/" + name)
    function = app.function(
        name="window",
        image=image,
        gpu=GPU,
        cpu=(2, 2),
        memory=(6144, 6144),
        retries=0,
        single_use_containers=True,
        min_containers=0,
        max_containers=1,
        buffer_containers=0,
        scaledown_window=IDLE,
        startup_timeout=STARTUP,
        timeout=TIMEOUT,
        serialized=True,
        block_network=True,
        restrict_modal_access=True,
    )(worker)
    return app, function


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--quote", action="store_true")
    choice.add_argument("--run", type=Path, metavar="CAMPAIGN")
    parser.add_argument("--max-estimate-usd", type=Decimal)
    parser.add_argument(
        "--chain",
        action="store_true",
        help="run the sustained tenant-history comparison instead of the matrix",
    )
    args = parser.parse_args()
    if bool(args.run) != (args.max_estimate_usd is not None):
        parser.error("paid mode requires both --run and --max-estimate-usd")
    if args.quote or args.run:
        billing = modal.Workspace.from_context().billing
        plan = quote(billing.rates())
        print(json.dumps(plan), file=sys.stderr if args.run else sys.stdout, flush=True)
        if args.quote:
            return
        guard(plan, args.max_estimate_usd)
    code, build_info = build()
    packets = [chain_inputs()] if args.chain else [inputs(w) for w in WINDOWS]
    files = (*FILES, "chain.py") if args.chain else FILES
    sources = {n: digest((HERE / n).read_bytes()) for n in files}
    build_info.update(files=sources, reference=ORACLE)
    app, fn = job(files)
    with tempfile.TemporaryDirectory(dir=os.environ["JCODE_SCRATCH_DIR"]) as path:
        cmd = reference(Path(path))
        if not args.run:
            print(json.dumps(build_info))
            return
        require(quote(billing.rates()) == plan, "rates changed")
        start = datetime.now(UTC).isoformat()
        attempt = claim(args.run)
        (attempt / "reserved.json").write_text(
            json.dumps({"started": start, "quote": plan})
        )
        print(f"campaign reservation: {attempt}", file=sys.stderr, flush=True)
        begin = monotonic_ns()
        with app.run(detach=False):
            (attempt / "app.id").write_text(app.app_id)
            print(f"attached {app.app_id}", file=sys.stderr, flush=True)
            device, replies, worker_ns, packaging_ns = fn.remote(
                code, packets, args.chain
            )
        client_ns = monotonic_ns() - begin
        print(
            f"attached call ended in {client_ns / 1e9:.3f}s",
            file=sys.stderr,
            flush=True,
        )
        # Only after app shutdown. Preserve an incomplete run for diagnosis,
        # never publish it as a timing result if any single check fails.
        header = {
            "started": start,
            "driver": device,
            "quote": plan,
            "build": build_info,
            "worker_ns": worker_ns,
            "packaging_ns": packaging_ns,
            "client_ns": client_ns,
        }
        (attempt / "unverified.json").write_text(json.dumps([header, replies]))
        if args.chain:
            ((samples, actual),) = replies
            recorded = chain_reference(cmd, packets[0])
            require(recorded["output"] == actual, "full tenant history mismatch")
            header["verified"] = {"chain": recorded}
        else:
            samples = [
                dict(name=w.name, **row)
                for w, (rows, _) in zip(WINDOWS, replies, strict=True)
                for row in rows
            ]
            header["verified"] = {
                w.name: verify(cmd, w, data, actual)
                for w, data, (_, actual) in zip(WINDOWS, packets, replies, strict=True)
            }
        require(
            sources == {n: digest((HERE / n).read_bytes()) for n in files},
            "worker files changed",
        )
        with (attempt / "result.jsonl").open("x") as f:
            for row in [header, *samples]:
                print(json.dumps(row, sort_keys=True, separators=(",", ":")), file=f)
        print(
            json.dumps(
                {
                    "hardware": device,
                    "worker_ns": worker_ns,
                    "windows": len(samples),
                    "verified": header["verified"],
                }
            )
        )


if __name__ == "__main__":
    main()
