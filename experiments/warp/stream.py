"""Long-lived counter sessions. No host refills or state resets inside an epoch."""

from hashlib import sha256
from statistics import median

import numpy as np

from cases import ORACLE
from resident import ALPHABET, CODES, check_equal, read, upload, worker_count


def messages(n, depth):
    if not n or n % 64 or not 1 <= depth <= 16 or n * depth > 2**20:
        raise ValueError("bad stream shape")
    initial = (np.arange(n) % 10).astype(np.uint32)
    # Random independent messages. Query at the start of each following
    # message makes a lost state handoff immediately visible in the output.
    commands = np.random.default_rng(479).integers(0, 16, (depth, 256, n), np.uint8)
    commands[:, 0, :] = 13
    # Each state/command pair also appears in a known reachable position.
    for digit in range(10):
        commands[0, 1 + 2 * digit, :16] = digit
        commands[0, 2 + 2 * digit, :16] = np.arange(16)
    table = ORACLE[:10, ALPHABET].astype(np.uint8)
    pair = (table[:, :, 0] << 4) | CODES[table[:, :, 1]]
    state = initial.astype(np.uint8)
    packed = (commands[:, 1::2] << 4) | commands[:, ::2]
    for column in commands.reshape(-1, n):
        v = pair[state, column]
        column[:] = v & 15
        state = v >> 4
    replies = (commands[:, 1::2] << 4) | commands[:, ::2]
    return (initial, packed), (state.astype(np.uint32), replies)


def tiled(data, simd):
    depth, _, n = data.shape
    # Only the physical orientation changes. All candidates read and write
    # exactly one nibble per command. Do not charge input placement here.
    size = 1 if simd else 4
    return (
        data.reshape(depth, 128 // size, size, n // 64, 64)
        .transpose(3, 0, 1, 4, 2)
        .copy()
    )


def stream(engines, n, depth, rounds):
    (initial, commands), (final, replies) = messages(n, depth)
    identity = sha256(commands).hexdigest()
    for e in engines:
        names = ["mail_tickets", "mail_simd"] if e.cpu else ["mail_tickets"]
        workers = worker_count(e, n)
        states = e.alloc(initial.nbytes)
        pages = e.alloc(commands.nbytes)
        control = upload(e, np.zeros(1, np.uint32))
        calls = {
            "mail_tickets": e.prepare(
                "mailbox",
                workers * 32,
                (n, depth, states, pages, e.table, control),
                control,
            )
        }
        if e.cpu:
            calls["mail_simd"] = e.prepare("mailbox_simd", n, (n, depth, states, pages))
        wall, device = {}, {}
        layouts = {
            name: (
                tiled(commands, name == "mail_simd"),
                tiled(replies, name == "mail_simd"),
            )
            for name in names
        }
        for r in range(-1, rounds):
            for name in names if r % 2 else names[::-1]:
                payload, wanted = layouts[name]
                e.write(states, initial)
                e.write(pages, payload)
                elapsed, gpu = e.run([calls[name]])
                if r >= 0:
                    wall.setdefault(name, []).append(elapsed)
                    if gpu is not None:
                        device.setdefault(name, []).append(gpu)
                if (
                    name == "mail_tickets"
                    and int(read(e, control, 1)[0]) != n // 64 + workers
                ):
                    raise AssertionError("mailbox ticket count")
                check_equal(read(e, states, n), final)
                check_equal(read(e, pages, wanted.nbytes, np.uint8), wanted.ravel())
        yield {
            "engine": e.name,
            "actors": n,
            "case": "mailbox",
            "depth": depth,
            "workers": workers,
            "hot": {
                "commands": n * depth * 256,
                "active": n,
                "turns": n * depth * 8,
                "completed": n * depth,
            },
            "sizes": {"mailbox": n * 4 + commands.nbytes + 4},
            "input_sha256": identity,
            "wall_ns": wall,
            "device_ns": device,
            "median_us": {k: round(median(v) / 1000, 3) for k, v in wall.items()},
        }
