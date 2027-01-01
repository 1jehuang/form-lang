"""Fixed public experiment geometry. The CUDA launcher never parses mailbox bytes."""

from dataclasses import dataclass

LIMIT = (1 << 32) - 1
RECORD = 1048
ROUNDS = 12
METHODS = ("tile1k", "tile8k", "share", "fused")
MODES = ("resident", "transfer")


@dataclass(frozen=True)
class Window:
    name: str
    tenants: int
    posts: int
    width: int
    stress: bool = False

    def __post_init__(self):
        if not (
            1 <= self.tenants <= 1024
            and 1 <= self.posts <= 8
            and 1 <= self.width <= 262144
            and self.slots * self.width <= 1 << 24
        ):
            raise ValueError("untrusted geometry")

    @property
    def slots(self):
        return self.tenants * self.posts

    @property
    def inbox(self):
        return 16 * self.tenants + RECORD * self.slots

    @property
    def header(self):
        return 16 * (self.tenants + self.slots)

    @property
    def stride(self):
        return 64 + 2048 + 4 * self.width + 64

    @property
    def outbox(self):
        return self.header + self.stride * self.slots

    @property
    def turns(self):
        return 2 if self.stress else 1

    @property
    def output(self):
        return self.outbox * self.turns

    def geometry(self, name):
        mode = {"tile1k": 1, "tile8k": 1, "share": 2, "fused": 0}[name]
        chunk = self.width if not mode else 8192 if name == "tile8k" else 1024
        return mode, chunk, self.slots * ((self.width + chunk - 1) // chunk)

    def order(self):
        # All four methods occur in every ordinal position three times per
        # transport mode. The two transports alternate which runs first.
        for r in range(1 if self.stress else ROUNDS + 1):
            for mode in MODES[:: -1 if r % 2 else 1]:
                for i in (0, 1, 3, 2):
                    yield r, mode, METHODS[(i + r) % 4]


WINDOWS = (
    Window("faults", 32, 4, 8231, True),
    Window("pressure", 128, 2, 1025, True),
    Window("wide", 8, 1, 262144),
    Window("medium", 64, 2, 65536),
    Window("mixed", 256, 4, 4096),
    Window("dense", 1024, 8, 1024),
)
