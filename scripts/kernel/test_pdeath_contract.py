"""Repin thread creation and parent-death implementation mutations, never the reflected plans.

Run nice -n 10 python3 scripts/kernel/test_pdeath_contract.py from the root.
Only the exact ArchFlow failure for each entry or cut counts as rejection.
"""
import os
from pathlib import Path
import tempfile

from test_scratch_contract import exercise


CASES = (
    # Ignore DETACHED only for the original ABI, and never together with PIDFD.
    ('Clone', 'cloneCall', 'flags = flags & 0xffffffffffbfffff',
     'flags = flags & 0xffffffffffbffffe'),
    ('Clone', 'cloneCall', 'if x == 0x401000 goto invalid', 'if x == 0x400000 goto invalid'),
    ('Clone', 'cloneCall', 'x = flags & 0x4000ff', 'x = flags & 0xff'),
    # Truncating arg2 would accept 2**32 + SIGTERM as SIGTERM.
    ('Delivery', 'identityDeath', 'if b > 64 goto invalid',
     'b = b & 0xffffffff\nif b > 64 goto invalid'),
    ('Delivery', 'identityDeath', 'ok = call userOk b 4 1', 'ok = call userOk b 4 0'),
    # A process must record its creating thread, not its own tid.
    ('Clone', 'cloneCall_publish', 'creating:\nx = load64 parent 8',
     'creating:\nx = load64 child 8'),
    # The surviving heir is not the departing creator.
    ('Delivery', 'taskDepart', 'call parentNotify leader id heir',
     'call parentNotify leader heir heir'),
    # A nonzero creator filter would miss group-wide notifications.
    ('Pending', 'signalChild', 'call parentNotify g 0 0', 'call parentNotify g 1 0'),
    # Never notify a matching creator's child from a different parent group.
    ('Delivery', 'parentNotify_scan', 'if ppid != pid goto next',
     'if ppid == pid goto next'),
)


if __name__ == '__main__':
    kernel = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp) / 'guest', kernel.glob('*.form'), 'Architecture.form', CASES)
