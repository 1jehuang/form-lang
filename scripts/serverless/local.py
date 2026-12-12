"""Local invocation driver. No network or untrusted native code loading.

A trusted caller owns one Lane. Identity and reservation never come from
payload fields. This driver is not a production authentication boundary.
"""
import ctypes as c
from dataclasses import dataclass
from pathlib import Path

U = c.c_uint64
LIMIT = 256
MAX = (1 << 64) - 1


class Result(c.Structure):
    _fields_ = [('ok', U), ('value', U)]


@dataclass(frozen=True)
class Reply:
    status: str
    value: int | None = None


class Lane:
    """Single-owner serialized lane. Do not share across threads."""

    def __init__(self, library: Path, fuel: int):
        if type(fuel) is not int or not 0 <= fuel <= MAX:
            raise ValueError('fuel must be a u64')
        self.epoch, self.fuel = 0, fuel
        self._mem = (U * LIMIT)()
        self._base = c.addressof(self._mem) // 8
        self._lib = c.CDLL(str(library.resolve()))
        self._lib.form_invoke.argtypes = [U] * 4
        self._lib.form_invoke.restype = Result
        self._lib.form_reset.argtypes = [U, U]
        self._lib.form_reset.restype = None

    def submit(self, epoch: int, arg: int, program: bytes, cancel=False) -> Reply:
        if (type(epoch) is not int or epoch != self.epoch or epoch >= MAX
                or type(arg) is not int or not 0 <= arg <= 255
                or type(program) is not bytes or type(cancel) is not bool):
            return Reply('rejected')
        if cancel:
            self.epoch += 1
            return Reply('cancelled')
        if len(program) > min(LIMIT, self.fuel):
            return Reply('rejected')
        self.fuel -= len(program)
        self.epoch += 1
        try:
            self._mem[:len(program)] = program
            ans = self._lib.form_invoke(arg, self._base, len(program), len(program))
            if ans.ok == 0 and ans.value == 0:
                return Reply('invalid')
            if ans.ok != 1 or ans.value > 255:
                raise RuntimeError('invalid native result')
            return Reply('result', ans.value)
        finally:
            self._lib.form_reset(self._base, LIMIT)


if __name__ == '__main__':
    import argparse
    import json
    from dataclasses import asdict
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=int, choices=range(256), metavar='U8')
    parser.add_argument('program', help='hex bytecode: 00 nop, 01 increment, 02 decrement')
    parser.add_argument('--fuel', type=int, default=LIMIT)
    args = parser.parse_args()
    if len(args.program) > 2 * LIMIT:
        parser.error('maximum 256 operations')
    lane = Lane(Path(__file__).resolve().parents[2] / '.lake/serverless/form.so', args.fuel)
    reply = lane.submit(0, args.input, bytes.fromhex(args.program))
    print(json.dumps(asdict(reply)))
    raise SystemExit(0 if reply.status == 'result' else 1)
