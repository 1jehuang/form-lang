"""OpenCL timestamps in nanoseconds. Never guess the device clock epoch."""


def durations(stamps):
    values = [int(end) - int(start) for start, end in stamps]
    if any(t < 0 for t in values):
        raise ValueError("negative OpenCL event duration")
    return values


def profile(stamps, slices, wall_ns):
    # OpenCL profiling on the Arc can give different commands different
    # timestamp epochs. The sum of individual event durations excludes gaps.
    # Report the raw span separately, even when it cannot describe this run.
    if slices < 1 or len(stamps) not in (slices, slices + 3):
        raise ValueError("unexpected kernel event count")
    ns = durations(stamps)
    total = sum(ns)
    if total > wall_ns:
        raise ValueError("kernel event sum exceeds enclosing wall")
    gaps = [int(stamps[i][0]) - int(stamps[i - 1][1]) for i in range(1, len(stamps))]
    span = int(stamps[-1][1]) - int(stamps[0][0])
    report = {
        "device_us": total / 1000,
        "chain_wall_us": wall_ns / 1000,
        "raw_span_us": span / 1000,
        "span_valid": all(gap >= 0 for gap in gaps) and total <= span <= wall_ns,
        "os_us": sum(ns[:slices]) / 1000,
        "max_slice_us": max(ns[:slices]) / 1000,
    }
    if len(ns) > slices:
        admit, compiler, retire = ns[slices:]
        report.update(compile_us=compiler / 1000, handoff_us=(admit + retire) / 1000)
    return report
