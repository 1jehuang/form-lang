"""Compare verified wall samples without assigning cloud prices to laptop hardware."""

import argparse
import json
from math import ceil, isfinite
from pathlib import Path
from statistics import mean, median


def contract(key):
    if key == "hot_transfers":
        return "roundtrip", "hot"
    if key.startswith("hot_"):
        return "hot", "hot"
    if key.startswith("mail_"):
        return "stream", "hot"
    if key.startswith("suspend_"):
        return "suspend", "hot"
    if key in ("cold_once", "cold_tickets"):
        return "compact", "cold"
    if key == "cold_tickets_emit" or key.endswith(
        ("_restore_run", "_restore_interleaved")
    ):
        return "visible", "cold"
    if key.endswith(("cold_pct_emit", "_wake_pct_run")):
        return "visible_1pct", "selected"
    if key.endswith("_wake_one"):
        return "restore_one", None
    return None, None


def collect(reports):
    # Only pool repeated trials with identical work and generated code.
    signatures, devices, groups = {}, {}, {}
    for report in reports:
        charge = report.get("plan", {}).get("hourly_usd")
        if charge is not None and (not isfinite(charge) or charge <= 0):
            raise ValueError("invalid hourly rate")
        if not report["results"]:
            raise ValueError("no measured work")
        for r in report["results"]:
            case = r["case"]
            target = report.get("target", r["engine"])
            # A mode without a team prefix means the configured team. Never
            # average e.g. 1 and 16 threads (or two different GPUs) as one.
            info = report.get("devices", {}).get(r["engine"], {})
            # Original CUDA reports include the fixed-width name buffer.
            processor = info.get("processor", "").rstrip(" \0")
            device = (r["engine"], processor, info.get("threads"))
            if devices.setdefault(target, device) != device:
                raise ValueError(f"{target}: mismatched devices or teams")
            sig = (
                report["identity"],
                r["input_sha256"],
                r["actors"],
                r["hot"],
                r.get("cold"),
                r.get("selected"),
            )
            if signatures.setdefault(case, sig) != sig:
                raise ValueError(f"{case}: mismatched inputs or binaries")
            for name, samples in r["wall_ns"].items():
                tier, stage = contract(name)
                if not tier:
                    continue
                done = r[stage]["completed"] if stage else 1
                if not done:
                    continue
                want = report["rounds"] if stage else max(report["rounds"], 31)
                if len(samples) != want or not all(
                    type(t) is int and t > 0 for t in samples
                ):
                    raise ValueError("invalid wall samples")
                mode = groups.setdefault((case, tier, target, name), (done, charge, []))
                if (done, charge) != mode[:2]:
                    raise ValueError("inconsistent completion count or price")
                mode[2].extend(samples)
    return groups


def summarize(reports, all_modes=False):
    return _summarize(collect(reports), all_modes)


def _summarize(groups, all_modes=False):
    rows = []
    for (case, tier, target, mode), (done, hourly, times) in groups.items():
        # Use the sum of wall time including stalls. Averages of individual
        # speeds, kernel-only rates and a per-trial fastest path all bias up.
        ns_per_result = mean(times) / done
        rows.append(
            {
                "case": case,
                "contract": tier,
                "target": target,
                "mode": mode,
                "completed_per_batch": done,
                "trials": len(times),
                "median_us": round(median(times) / 1e3, 3),
                "p95_us": round(sorted(times)[ceil(len(times) * 0.95) - 1] / 1e3, 3),
                "per_second": 1e9 / ns_per_result,
                "usd_per_billion": None
                if hourly is None
                else ns_per_result * hourly / 3600,
            }
        )
    if all_modes:
        return rows
    best = {}
    for r in rows:
        key = (r["case"], r["contract"], r["target"])
        if key not in best or r["per_second"] > best[key]["per_second"]:
            best[key] = r
    return list(best.values())


def holdout(reports):
    """Choose on the first complete build and score only the second one."""
    if len(reports) != 2:
        raise ValueError("holdout requires two matching reports, selection then test")
    train, test = reports
    collect(reports)  # Reject different inputs, kernels, teams and prices.
    return _score(collect([train]), collect([test]))


def split_trials(reports):
    """One run per worker: choose on the earlier half and price the remainder.

    Unlike holdout(), this does not test sensitivity to machine or build.
    Split each measured method separately, including the longer wake-one runs.
    """
    groups = collect(reports)
    # A concatenation of separate builds is not an ordered within-run split.
    if sum(len(collect([report])) for report in reports) != len(groups):
        raise ValueError("repeated modes across reports, use --holdout instead")
    return price_groups(groups, split=True)


def price_groups(groups, split=False):
    """Score fixed methods after grouping verified samples, optionally held out."""
    if not split:
        return _summarize(groups)
    train, test = {}, {}
    for key, (done, price, samples) in groups.items():
        middle = len(samples) // 2
        if not middle:
            raise ValueError("split requires at least two trials per mode")
        train[key] = (done, price, samples[:middle])
        test[key] = (done, price, samples[middle:])
    return _score(train, test)


def _score(train, test):
    if train.keys() != test.keys():
        raise ValueError("holdout requires matching targets and modes")

    def key(row):
        return row["case"], row["contract"], row["target"], row["mode"]

    selected = {key(r) for r in _summarize(train)}
    return [r for r in _summarize(test, all_modes=True) if key(r) in selected]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("files", type=Path, nargs="+")
    selection = ap.add_mutually_exclusive_group()
    selection.add_argument("--all-modes", action="store_true")
    selection.add_argument(
        "--holdout", action="store_true", help="select on report A and score only B"
    )
    selection.add_argument(
        "--split-trials",
        action="store_true",
        help="select on the first half of one run per worker, score the remainder",
    )
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args()
    reports = [
        json.loads(line)
        for f in args.files
        for line in f.read_text().splitlines()
        if line.strip()
    ]
    if args.holdout:
        rows, label = holdout(reports), "A-selected mode"
    elif args.split_trials:
        rows, label = split_trials(reports), "early-selected mode"
    else:
        rows, label = summarize(reports, args.all_modes), "fixed mode"
    if args.json:
        print(json.dumps(rows, indent=2))
        return
    print(
        f"case       contract       engine          {label:27}  median us    p95 us       /second   $/billion"
    )
    for r in sorted(
        rows,
        key=lambda x: (
            x["case"],
            x["contract"],
            x["usd_per_billion"] or 0,
            -x["per_second"],
        ),
    ):
        cost = r["usd_per_billion"]
        price = "-" if cost is None else f"{cost:.6g}"
        print(
            f"{r['case']:10} {r['contract']:14} {r['target']:15} {r['mode']:27} "
            f"{r['median_us']:10.1f} {r['p95_us']:9.1f} {r['per_second']:13,.0f} {price:>11}"
        )


if __name__ == "__main__":
    main()
