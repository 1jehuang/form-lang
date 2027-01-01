"""Offline chain fixture and independent full-history replay. Never sent to Modal."""

from collections import Counter
from hashlib import sha256
from struct import pack

from chain import IMAGE, SOURCE, STEPS, TURN
from fixtures import expected, program
from link import digest, require
from window import RECORD


def chain_inputs():
    w = TURN
    # One in 32 tenants exhausts its budget halfway through the stream.
    data = bytearray()
    for t in range(w.tenants):
        turns = STEPS if t % 32 else STEPS // 2
        data.extend(pack("<4I", t + 1, 100 + t, turns * w.width, 1))
    for i in range(STEPS):
        for t in range(w.tenants):
            src = program(w, i * w.tenants + t)
            # Isolated invalid posts surrounded by valid requests. Replays,
            # neighboring identities, wrong ports and insufficient submitted fuel.
            owner, seq, port, fuel = t + 1, 100 + t + i, 1, w.width
            if t % 32 == 1 and i in (5, 11):
                owner += 1
            elif t % 32 == 2 and i == 9:
                seq -= 1
            elif t % 32 == 3 and i == 12:
                port = 2
            elif t % 32 == 4 and i == 4:
                fuel -= 1
            require(len(src) <= 1024, "unexpected fixture width")
            data.extend(pack("<6I1024s", owner, seq, port, len(src), fuel, 256, src))
    require(len(data) == SOURCE, "wrong source size")
    return bytes(data)


def chain_reference(command, raw):
    w = TURN
    size = 16 * w.tenants
    state = raw[:size]
    history, result, counts = [], sha256(), Counter()
    for i in range(STEPS):
        start = size + i * w.slots * RECORD
        page, outcomes = expected(
            w, state + raw[start : start + w.slots * RECORD], command
        )
        require(len(page) * STEPS == IMAGE, "wrong page")
        result.update(page)
        history.append(outcomes)
        counts.update(outcomes)
        state = page[:size]
    require(
        counts == {"0": 15968, "6": 64, "7": 32, "8": 32, "9": 32, "11": 256},
        "unexpected chain outcomes",
    )
    return {
        "input": digest(raw),
        "output": result.hexdigest(),
        "outcomes": dict(counts),
        "history": history,
    }
