"""Differential acceptance checks. Called on every real backend before benchmarking."""

import numpy as np

from cases import reference, sample
from resident import (
    ALPHABET,
    Buckets,
    Cold,
    Frames,
    Hot,
    Queue,
    Selection,
    check_equal,
    layout,
    read,
)


def regression(e, source):
    for ids in ([], [-1], [1, 1], [3, 2], [5], [0.5]):
        try:
            Selection(e, 5, ids)
        except ValueError:
            continue
        raise AssertionError(f"accepted bad wake {ids}")

    def exercise(data, *, public=False, modes=None, partial=False, conventional=False):
        n = len(data[0])
        all_ids = Selection(e, n)
        hot, out = Hot(e, n), Hot(e, n)
        physical = layout(e, data)
        hot.put(physical)
        final = reference(data, 256)
        expected = layout(e, final)
        # Test ragged claims and the exact nonempty A/B turn order.
        q = Queue(hot, all_ids, audit=True, multiple=1)
        e.run([q.call])
        q.verify(data)
        hot.verify(expected)
        if partial:
            hot.put(physical)
            bins = Buckets(hot)
            q = Queue(hot, bins, audit=True, multiple=1)
            e.run([*bins.build, q.call])
            bins.verify(data[0])
            q.verify(data)
            hot.verify(expected)
            del bins
        hot.put(physical)
        e.run([hot.sweep(32)] * 8)
        hot.verify(expected)
        if e.cpu:
            hot.put(physical)
            e.run([hot.native()])
            hot.verify(expected)
        hot.put(physical)
        cold = Cold(hot, public)
        e.run([cold.freeze])
        cold.compact()
        cold.verify(data, source)
        if modes is not None:
            check_equal(read(e, cold.heads, n) >> 29, np.asarray(modes))
        out.put(tuple(np.full_like(a, 0xA5) for a in physical))
        e.run([cold.thaw(all_ids, out)])
        out.verify(physical)
        e.run([cold.thaw(all_ids, out, finish=True)])
        out.verify(expected)
        cold.verify(data, source)
        if conventional and e.cpu:
            for codec in ("lz4", "zstd"):
                frames = Frames(hot, codec)
                e.run([frames.encode])
                frames.compact()
                for sel in (all_ids, Selection(e, n, np.arange(0, n, 7))):
                    buf = Hot(e, sel.m)
                    e.run([frames.thaw(sel, buf)])
                    buf.verify(layout(e, sel.subset(data)))
        # Remove the original dense input before mutating compact state.
        del q, hot
        mid = data
        if partial:
            ids = np.arange(1, n, 3)
            sel = Selection(e, n, ids)
            q = Queue(cold, sel, rounds=1, audit=True, multiple=1)
            e.run([q.call])
            q.verify(data)
            mid = tuple(a.copy() for a in data)
            for arr, updated in zip(mid, reference(sel.subset(data), 32), strict=True):
                arr[ids] = updated
            cold.verify(mid, source)
            buf = Hot(e, sel.m)
            e.run([cold.thaw(sel, buf)])
            buf.verify(layout(e, sel.subset(mid)))
            e.run([cold.thaw(sel, buf, finish=True)])
            buf.verify(layout(e, sel.subset(final)))
            cold.verify(mid, source)
        q = Queue(cold, all_ids, audit=True, multiple=1)
        e.run([q.call])
        q.verify(mid)
        cold.verify(final, source)
        e.run([cold.thaw(all_ids, out)])
        out.verify(expected)

    if e.cpu:
        # Each possible tail after one complete interleaved tile, plus a
        # selection too small for even one tile. Restore from an odd cursor.
        for n in (1, *range(8, 16)):
            data = reference(sample("counter", n), 33)
            hot = Hot(e, n)
            hot.put(layout(e, data))
            e.run([hot.counter8(data)])
            hot.verify(layout(e, reference(data, 256)))

    # Every byte transition at all four word positions, with high-bit neighbors.
    reg, page = sample("mixed", 4 * 14 * 256)
    reg[:, 0] = np.tile(np.repeat(np.arange(14), 256), 4)
    reg[:, 1] = 4 + np.repeat(np.arange(4), 14 * 256)
    reg[:, 2], reg[:, 3] = 1, 256
    page[:] = 0xFF
    page[np.arange(len(page)), reg[:, 1]] = np.arange(len(page)) % 256
    exercise((reg, page))
    # Both replies and the carried digit for every palette pair at every
    # possible pre-state. A single-step packet would not test composition.
    reg, page = sample("counter", 10 * 256)
    digit, byte = np.divmod(np.arange(len(reg)), 256)
    reg[:, 0], reg[:, 2] = digit, 2
    page[:, 0], page[:, 1] = ALPHABET[byte & 15], ALPHABET[byte >> 4]
    exercise((reg, page), modes=np.full(len(reg), 3))
    reg, page = sample("masks", 65536)
    reg[:, 0] = 10 + np.arange(65536) % 4
    exercise((reg, page), modes=np.where(np.arange(65536) == 65535, 0, 2))
    reg, page = sample("counter", 257**2)
    reg[:, 1], reg[:, 2] = np.divmod(np.arange(len(reg)), 257)
    page[:, :16] = ALPHABET
    exercise((reg, page), modes=np.full(len(reg), 3))
    # Odd nibble, unaligned prefix, unused nonzero tail, zero-to-'?' and
    # an invalid palette byte after the last reachable command.
    reg, page = sample("counter", 6)
    reg[:, 1:3] = [[3, 1], [3, 32], [0, 256], [255, 1], [0, 0], [5, 1]]
    reg[:2, 3] = 5
    page[:2, 8:] = 0
    page[1, 8] = 42
    page[2] = 0
    page[4] = 0
    reg[4, 3] = 0
    page[5, 255] = 0xFF
    exercise((reg, page), modes=[1, 0, 0, 3, 1, 0], partial=True)
    # Multiple periods, arbitrary cursors, mutations before, at and beyond pc.
    data = sample("source", 3001, source)
    data[0][:, 2] = np.arange(3001) % 257
    data[0][0, 2] = 37
    reg, page = reference(data, 37)
    reg[:, 2] = 256
    reg[2, 3] = 70
    page[0, 0] ^= 1
    page[1, 1] ^= 1
    page[2, 255] ^= 1
    modes = np.full(len(reg), 4)
    modes[:3] = 0
    exercise((reg, page), public=True, modes=modes, partial=True, conventional=True)
    exercise(sample("source", 1, source), public=True, modes=[4])
    exercise(sample("mixed", 37), partial=True)
    # Force repeated claims, highly uneven pairs, a sole live tail and one
    # terminal miss per worker. No fixed-size-grid forward-progress premise.
    g = e.workers if e.cpu else ((e.units + 3) // 4) * 4
    n = 256 * g + 1
    reg, page = sample("counter", n)
    reg[(np.arange(n) // 64) % g != 0, 2] = 0
    exercise((reg, page), partial=True)
