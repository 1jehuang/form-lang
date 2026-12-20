"""TEST ONLY: check.py without the envelope digest, so mutated images reach the
Form filters and legacy checks. Never used by the production path (check.py has no flag for it).

Also caches the KPagesPinned proof check across a test run: a success marker keyed by sha256 of
the KPagesPinned import closure and the ./form binary. Production check.py checks every time."""
import hashlib
import os
from pathlib import Path
import sys
import tempfile

import check


def cached_pinned_proof():
    h = hashlib.sha256(check.closure_text(check.PINNED).encode())
    h.update((check.ROOT / 'form').read_bytes())
    marker = Path(os.environ.get('JCODE_SCRATCH_DIR') or tempfile.gettempdir()) / f'kp-pinned-{h.hexdigest()}.ok'
    if marker.exists():
        return True
    ok = check.pinned_proof_checks()
    if ok:
        marker.touch()
    return ok


if __name__ == '__main__':
    check.PINNED_PROOF = cached_pinned_proof
    sys.exit(check.main(skip_envelope=True))
