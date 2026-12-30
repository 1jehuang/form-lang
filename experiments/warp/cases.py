"""Independent byte oracle, deterministic workloads, and compact-image checks."""

import numpy as np


def step(s, b):
    if s == 10:
        return s, bytes([b]).upper()[0]
    if s == 11:
        return s, bytes([b]).lower()[0]
    if s == 12:
        for base in (65, 97):
            if base <= b < base + 26:
                return s, base + (b - base + 13) % 26
        return s, b
    if s == 13:
        return s, 35 if 48 <= b <= 57 else b
    if 48 <= b <= 57:
        return b - 48, b
    if b == 10:
        return s, b
    if b not in b"+-!?":
        return s, 63
    new = {43: (s + 1) % 10, 45: (s - 1) % 10, 33: 0, 63: s}[b]
    return new, 48 + new


ORACLE = np.array([[step(s, b) for b in range(256)] for s in range(14)], np.uint16)


def validate(reg, page):
    n = len(reg)
    if not (
        0 < n <= 2**20
        and reg.shape == (n, 4)
        and page.shape == (n, 256)
        and reg.dtype == np.uint64
        and page.dtype == np.uint8
        and np.all(reg[:, 0] < 14)
        and np.all(reg[:, 1] <= reg[:, 3])
        and np.all(reg[:, 2:] <= 256)
    ):
        raise ValueError("invalid actor state or page")


def sample(name, n, source=None):
    rng = np.random.default_rng(20261230)
    reg = np.zeros((n, 4), np.uint64)
    reg[:, 2:] = 256
    page = rng.integers(0, 256, (n, 256), np.uint8)
    if name == "counter":
        reg[:, 0] = np.arange(n) % 10
        page = np.frombuffer(b"+++--???01239!\nx", np.uint8)[page % 16]
    elif name in ("mixed", "grouped"):
        # Same requests in either case. A grouped run pays no online sorting
        # cost: it measures an upper opportunity for placement, not a policy.
        role = rng.integers(0, 5, n)
        reg[:, 0] = np.where(role == 0, rng.integers(0, 10, n), role + 9)
        reg[:, 2] = rng.integers(0, 257, n)
        reg[:, 3] = rng.integers(0, 257, n)
        page[np.arange(256) >= reg[:, 3, None]] = 0
        if name == "grouped":
            perm = np.lexsort((np.minimum(reg[:, 2], reg[:, 3]), role))
            reg, page = reg[perm], page[perm]
    elif name == "source":
        reg[:, 0] = 10 + np.arange(n) % 4
        if source is None:
            from build import FIP

            source = b"".join(
                (FIP / f"{f}.form").read_bytes()
                for f in ("AppCase", "AppReply", "FpRun")
            )
        page = np.resize(np.frombuffer(source, np.uint8), page.shape)
    elif name == "sparse":
        reg[:, 0] = 13
        page.reshape(n, 16, 16)[rng.random((n, 16)) < 0.75] = 0
    elif name == "masks" and n == 65536:
        # All 2^16 masks, including entirely zero and entirely dense pages.
        blocks = page.reshape(n, 16, 16)
        blocks[:, :, 0] = 1
        blocks[(np.arange(n)[:, None] & (1 << np.arange(16))) == 0] = 0
        reg[:, 0] = np.arange(n) % 14
        reg[:, 1] = np.arange(n) % 257
        reg[:, 2] = 256 - reg[:, 1]
    else:
        raise ValueError(name)
    validate(reg, page)
    return reg, page


def reference(data, quantum):
    reg, page = (a.copy() for a in data)
    state, pc, fuel, length = reg.T
    stop = np.minimum(length, pc + np.minimum(fuel, quantum))
    for j in range(256):
        active = np.flatnonzero((pc <= j) & (j < stop))
        pairs = ORACLE[state[active], page[active, j]]
        state[active], page[active, j] = pairs.T
    fuel -= stop - pc
    pc[:] = stop
    return reg, page


def same(actual, expected):
    for name, a, e in zip(("registers", "bytes"), actual, expected, strict=True):
        if not np.array_equal(a, e):
            np.testing.assert_array_equal(a, e, err_msg=name)


def spans(offsets, sizes, total):
    # Sorting nonempty spans makes atomic allocation order irrelevant. Use
    # wide host indices and check every interior endpoint, not just the sum.
    indices = np.flatnonzero(sizes)
    indices = indices[np.argsort(offsets[indices])]
    ends = np.cumsum(sizes[indices], dtype=np.uint64)
    if (
        np.any(offsets > total)
        or sizes.sum(dtype=np.uint64) != total
        or not np.array_equal(offsets[indices], ends - sizes[indices])
    ):
        raise ValueError("not a partition of the compact payload")
    return indices


def check_image(data, directory, payload, count):
    reg, page = data
    tags, masks, offsets = directory
    expected = reg @ np.array([1, 16, 8192, 4194304], dtype=np.uint64)
    np.testing.assert_array_equal(tags, expected)
    blocks = page.reshape(-1, 16, 16)
    keep = np.any(blocks, axis=2)
    np.testing.assert_array_equal(masks, keep @ (1 << np.arange(16)))
    order = spans(offsets, keep.sum(axis=1, dtype=np.uint64), count)
    np.testing.assert_array_equal(payload.reshape(-1, 16), blocks[order][keep[order]])
    return directory.nbytes + payload.nbytes + 4
