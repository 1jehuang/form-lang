"""Form Warp's device arenas and independent representation / scheduling checks."""

from hashlib import sha256

import numpy as np

from cases import ORACLE, spans, validate

ALPHABET = np.frombuffer(b"0123456789+-!?\nx", np.uint8)
CODES = np.full(256, 255, np.uint8)
CODES[ALPHABET] = np.arange(16)
KINDS = ("raw", "prefix", "sparse", "palette", "public")


def packed(reg):
    return (reg @ np.array([1, 16, 8192, 4194304], np.uint64)).astype(np.uint32)


def upload(device, data):
    assert data.flags.c_contiguous
    buf = device.alloc(data.nbytes)
    device.write(buf, data)
    return buf


def read(device, src, size, dtype=np.uint32):
    out = np.empty(size, dtype)
    if size:
        device.read(src, out)
    return out


def check_equal(actual, expected):
    if not np.array_equal(actual, expected):
        np.testing.assert_array_equal(actual, expected)


def bind(device, packet):
    _, raw, image, identity = packet
    if (
        identity["table_sha256"] != sha256(raw).hexdigest()
        or identity["image_sha256"] != sha256(image).hexdigest()
        or not 256 <= len(image) < 2**29
    ):
        raise ValueError("bad finite image")
    table = np.frombuffer(raw, np.uint16).reshape(14, 256)
    check_equal(table, ORACLE[:, :, 0] * 256 + ORACLE[:, :, 1])
    small = table[:10, ALPHABET]
    replies = CODES[small & 255]
    if (replies >= 16).any():
        raise ValueError("counter alphabet is not closed")
    small = (small & 0xFF00) | replies
    # Compose two genuine FIP steps. Low nibble runs first, and the next
    # digit indexes the second operation. Save both replies, not just state.
    b = np.arange(256)
    lo = small[:, b & 15]
    hi = small[lo >> 8, b >> 4]
    pairs = (hi & 0xFF00) | ((hi & 15) << 4) | (lo & 15)
    device.cpu = device.name == "cpu"
    device.table = upload(
        device, np.concatenate([table.ravel(), small.ravel(), pairs.ravel()])
    )
    device.alphabet = upload(device, np.concatenate([CODES, ALPHABET]))
    device.image = upload(device, np.frombuffer(image + image[:256], np.uint8))
    device.period = len(image)
    return device


def layout(e, data):
    validate(*data)
    reg, page = data
    words = np.ascontiguousarray(page).view(np.uint32)
    return packed(reg), words if e.cpu else words.T.copy()


class Hot:
    def __init__(self, e, n):
        self.e, self.n = e, n
        self.tags, self.pages = e.alloc(4 * n), e.alloc(256 * n)

    def put(self, physical):
        self.e.write(self.tags, physical[0])
        self.e.write(self.pages, physical[1])

    def verify(self, physical):
        for buf, expected in zip((self.tags, self.pages), physical, strict=True):
            actual = np.empty_like(expected)
            self.e.read(buf, actual)
            check_equal(actual, expected)

    def sweep(self, quantum=256):
        # The dense, identity-order path never reads heads or IDs.
        args = (
            self.n,
            self.n,
            self.tags,
            self.tags,
            self.pages,
            self.tags,
            self.e.table,
            0,
            quantum,
        )
        return self.e.prepare("sweep", self.n, args)

    def counter8(self, data):
        reg = data[0]
        if not (
            self.e.cpu
            and len(reg) == self.n
            and np.all(reg[:, 0] < 10)
            and np.all(reg[:, 1] == reg[0, 1])
            and np.all(reg[:, 2] == 256 - reg[0, 1])
            and np.all(reg[:, 3] == 256)
        ):
            raise ValueError("ineligible counter specialization")
        return self.e.prepare(
            "interleaved", self.n, (self.n, self.tags, self.pages, self.e.table)
        )

    def native(self, quantum=256):
        return self.e.prepare(
            "native", self.n, (self.n, self.tags, self.pages, self.e.table, quantum)
        )


class Selection:
    """Schedule in physical order. Sparse selections are sorted, unique and in bounds."""

    def __init__(self, e, n, ids=None):
        if ids is None:
            self.m, self.ids, self.index = n, e.table, slice(None)
        else:
            ids = np.asarray(ids)
            if (
                ids.ndim != 1
                or ids.dtype.kind not in "iu"
                or not 0 < len(ids) < n
                or ids[0] < 0
                or ids[-1] >= n
                or np.any(ids[1:] <= ids[:-1])
            ):
                raise ValueError("wake must name an ordered set of distinct owners")
            self.m, self.ids, self.index = (
                len(ids),
                upload(e, ids.astype(np.uint32)),
                ids,
            )

    def subset(self, data):
        return tuple(x[self.index] for x in data)


class Buckets:
    """A full permutation of hot IDs produced inside the timed submission."""

    def __init__(self, arena):
        self.e, self.m = arena.e, arena.n
        e, n = self.e, self.m
        hist, ranks, self.ids = e.alloc(41 * 4), e.alloc(n * 4), e.alloc(n * 4)
        self.build = [
            e.prepare("reset_bins", 41, (hist,)),
            e.prepare("classify", n, (n, arena.tags, hist, ranks)),
            e.prepare("reorder", n, (n, hist, ranks, self.ids)),
        ]

    def verify(self, reg):
        self.index = read(self.e, self.ids, self.m)
        check_equal(np.sort(self.index), np.arange(self.m))
        take = np.minimum(reg[:, 3] - reg[:, 1], reg[:, 2])
        role = np.maximum(9, reg[:, 0]) - 9
        bins = np.where(take, 8 * role + (take + 31) // 32, 0)
        check_equal(bins[self.index], np.sort(bins))


def worker_count(e, m, multiple=8):
    if e.cpu:
        return e.workers
    # Each CUDA block carries four independently ticketed 32-lane workers.
    granule = 4 if e.name == "cuda" else 1
    groups = min(e.units * multiple, (m + 63) // 64)
    return (groups + granule - 1) // granule * granule


class Queue:
    def __init__(self, arena, selection, rounds=8, audit=False, multiple=8):
        self.e, self.selection = arena.e, selection
        e, sel = self.e, selection
        self.rounds = rounds
        if not 1 <= rounds <= 8:
            raise ValueError("unbounded service epoch")
        self.workers = worker_count(e, sel.m, multiple)
        self.pairs = (sel.m + 63) // 64
        self.log_size = 1 + 35 * self.pairs + self.workers + 1 if audit else 1
        log = np.zeros(self.log_size, np.uint32)
        if audit:
            log[-1] = 0xBAADF00D
        self.control = upload(e, log)
        cold = isinstance(arena, Cold)
        args = (
            arena.n,
            sel.m,
            arena.tags
            if sel.m == arena.n and not isinstance(sel, Buckets)
            else sel.ids,
            arena.tags,
            arena.pages,
            arena.heads if cold else arena.tags,
            e.table,
            int(cold),
            rounds,
            self.control,
            int(audit),
        )
        self.call = e.prepare("serve", self.workers * 32, args, self.control)

    def verify(self, data):
        log = read(self.e, self.control, self.log_size)
        p, g = self.pairs, self.workers
        if int(log[0]) != p + g or int(log[-1]) != 0xBAADF00D:
            raise AssertionError("wrong ticket total or overwritten canary")
        check_equal(log[1 : 1 + 2 * p], np.ones(2 * p, np.uint32))
        owners = log[1 + 2 * p : 1 + 3 * p]
        if np.any(owners >= g) or (p > g and np.bincount(owners).max() < 2):
            raise AssertionError("worker ownership")
        check_equal(np.sort(log[-1 - g : -1]), np.arange(p, p + g))
        reg = data[0][self.selection.index]
        need = np.minimum(reg[:, 2], reg[:, 3] - reg[:, 1])
        need = np.pad(need, (0, 64 * p - len(need))).reshape(p, 2, 32)
        order = np.ones((p, 32), np.uint32)
        for r in range(self.rounds):
            for slot in (0, 1):
                live = need[:, slot, :] > 32 * r
                order[live] = 2 * order[live] + slot
        check_equal(log[1 + 3 * p : 1 + 35 * p], order.ravel())


class Cold:
    def __init__(self, hot, public):
        self.e, self.n, self.tags = hot.e, hot.n, hot.tags
        e, n = self.e, self.n
        self.period = e.period if public else 0
        self.heads, self.pages, self.count = (
            e.alloc(4 * n),
            e.alloc(256 * n),
            e.alloc(4),
        )
        args = (
            n,
            self.tags,
            hot.pages,
            self.heads,
            self.pages,
            self.count,
            e.alphabet,
            e.image,
            self.period,
        )
        self.freeze = e.prepare("freeze", n, args, self.count)

    def compact(self):
        # A single four-byte high-water mark read at admission. All payload
        # movement is device-local. Release the worst-case buffer and do not
        # retain the original hot pages in the compact arena.
        self.words = int(read(self.e, self.count, 1)[0])
        if self.words > 64 * self.n:
            raise ValueError("oversized checkpoint")
        small = self.e.alloc(4 * self.words)
        self.e.copy(small, self.pages, 4 * self.words)
        self.pages = small
        del self.freeze

    def sweep(self, sel):
        args = (
            self.n,
            sel.m,
            self.tags if sel.m == self.n else sel.ids,
            self.tags,
            self.pages,
            self.heads,
            self.e.table,
            1,
            256,
        )
        return self.e.prepare("sweep", sel.m, args)

    def thaw(self, sel, out, *, finish=False):
        if out.n != sel.m:
            raise ValueError("wrong restore capacity")
        if finish and out.tags is self.tags:
            raise ValueError("fused wake must preserve its checkpoint")
        args = (
            self.n,
            sel.m,
            sel.ids,
            self.tags,
            self.heads,
            self.pages,
            self.e.alphabet,
            self.e.image,
            out.tags,
            out.pages,
        )
        if finish:
            return self.e.prepare("thaw_run", sel.m, (*args, self.e.table))
        return self.e.prepare("thaw", sel.m, args)

    def verify(self, data, source):
        """Check offsets, every representation and bytes without using native thaw."""
        reg, page = data
        e, n = self.e, self.n
        check_equal(read(e, self.tags, n), packed(reg))
        heads = read(e, self.heads, n)
        kind, pos = heads >> 29, (heads & 0x1FFFFFFF).astype(np.int64)
        if np.any(kind >= len(KINDS)):
            raise AssertionError("unknown kind")
        pool = read(e, self.pages, self.words)
        blocks = page.reshape(n, 16, 16)
        keep = np.any(blocks, axis=2)
        counts = keep.sum(axis=1)
        words = np.select(
            [kind == 0, kind == 1, kind == 2, kind == 3],
            [64, ((reg[:, 3] + 3) // 4).astype(np.int64), 1 + 4 * counts, 32],
            default=0,
        )
        spans(np.where(kind == 4, 0, pos), words, self.words)
        for k in range(5):
            live = np.flatnonzero(kind == k)
            if not live.size:
                continue
            if k == 4:
                if not self.period or np.any(reg[live, 0] < 10):
                    raise AssertionError("illegal public page")
                check_equal(pos[live], live * 256 % self.period)
                image = np.frombuffer(source + source[:256], np.uint8)
                for begin in range(0, len(live), 4096):
                    rows = live[begin : begin + 4096]
                    j = np.arange(256)[None, :]
                    raw = image[pos[rows, None] + j]
                    expected = np.where(
                        j < reg[rows, 1, None], ORACLE[reg[rows, 0, None], raw, 1], raw
                    )
                    check_equal(expected, page[rows])
                continue
            if k == 2:
                if np.any(reg[live, 0] < 10):
                    raise AssertionError("zero block not closed under counter")
                check_equal(pool[pos[live]], keep[live] @ (1 << np.arange(16)))
            if k == 3 and np.any(reg[live, 0] >= 10):
                raise AssertionError("palette not closed under this role")
            # Bound the temporary index matrix, including for million-actor tests.
            for begin in range(0, len(live), 4096):
                rows = live[begin : begin + 4096]
                idx = pos[rows, None] + np.arange(64)[None, :]
                if k == 2:
                    idx += 1
                    mask = np.arange(64) < 4 * counts[rows, None]
                    check_equal(
                        pool[idx[mask]].view(np.uint8).reshape(-1, 16),
                        blocks[rows][keep[rows]],
                    )
                elif k == 3:
                    raw = pool[idx[:, :32]].view(np.uint8)
                    check_equal(ALPHABET[raw & 15], page[rows, ::2])
                    check_equal(ALPHABET[raw >> 4], page[rows, 1::2])
                else:
                    mask = np.arange(64) < words[rows, None]
                    actual = np.zeros_like(idx, dtype=np.uint32)
                    actual[mask] = pool[idx[mask]]
                    check_equal(actual.view(np.uint8), page[rows])
        self.kinds = dict(
            zip(KINDS, np.bincount(kind, minlength=5).tolist(), strict=True)
        )
        # All per-page, allocator and alphabet bytes. The transition table is
        # charged separately as resident executable data, not per snapshot.
        self.size = (
            8 * n
            + max(1, 4 * self.words)
            + 4
            + 272
            + (self.period + 256 if self.period else 0)
        )


class Frames:
    def __init__(self, hot, name):
        self.e, self.n, self.tags = hot.e, hot.n, hot.tags
        e, n = self.e, self.n
        self.zstd = int(name == "zstd")
        self.dir, self.pages = e.alloc(8 * ((n + 255) // 256)), e.alloc(n * 256)
        encode = e.prepare("encode", n, (n, hot.pages, self.dir, self.pages, self.zstd))

        def checked():
            size = encode()
            if not 0 < size <= n * 256:
                raise ValueError("codec refused frame")
            return size

        self.encode = checked

    def compact(self):
        size = self.e.result
        if not 0 < size <= self.n * 256:
            raise AssertionError("codec failure")
        spans(self.dir.view(np.uint32)[::2], self.dir.view(np.uint32)[1::2], size)
        self.pages = self.pages[:size].copy()
        self.size = self.n * 4 + self.dir.size + size
        del self.encode

    def thaw(self, sel, out):
        args = (
            self.n,
            sel.m,
            sel.ids,
            self.tags,
            self.dir,
            self.pages,
            out.tags,
            out.pages,
            self.zstd,
        )
        fn = self.e.prepare("decode", sel.m, args)

        def checked():
            if fn():
                raise ValueError("frame decode failed")

        return checked
