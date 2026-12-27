"""Reject weakened pipe grants after repinning the changed module closure."""
import os
from pathlib import Path
import tempfile

from test_scratch_contract import ROOT, exercise


CASES = (
    ('RunOptions', 'runOption', 'seen = seen | 1040', 'seen = seen | 16'),
    ('Egress', 'ngPipe', 'if n > 1073741824 goto bad', 'if n > 1073741825 goto bad'),
    ('Egress', 'ngAdd', 'if v == 0xffffffff goto bad', 'if v != 0xffffffff goto bad'),
    # Nonblocking is not enough: the file description must be read-only and a pipe.
    ('Egress', 'ngOpen', 'rc = rc & 2051', 'rc = rc & 2048'),
    ('Egress', 'ngOpen', 'if rc != 0x1000 goto denied', 'if rc == 0x1000 goto denied'),
    ('Egress', 'ngFeed', 'if a != 0x0200007f goto denied', 'if a != 0x0100007f goto denied'),
    ('Egress', 'ngFeed', 'if b != 0 goto invalid\nif op == 18 goto receive',
     'if b != 0 goto invalid\nif op == 17 goto receive'),
    ('Egress', 'ngFeed', 'if phase != 0 goto denied', 'if phase == 0 goto denied'),
    ('Egress', 'ngRoute', 'if v == 0xffffffff goto pipe', 'if v != 0xffffffff goto pipe'),
    # Debit the actual successful transfer, never an offered or unbounded size.
    ('Egress', 'ngRead', 'if n <= remaining goto bounded', 'if n >= remaining goto bounded'),
    ('Egress', 'ngRead', 'remaining = remaining - r', 'remaining = remaining - n'),
)


if __name__ == '__main__':
    manifest = ROOT / 'scripts/kernel/tenant/launcher.sha256'
    files = (ROOT / row.split()[1] for row in manifest.read_text().splitlines())
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        exercise(Path(tmp) / 'host', files, 'BanksProfile.form', CASES)
