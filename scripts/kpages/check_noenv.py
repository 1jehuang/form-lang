"""TEST ONLY: check.py without the envelope digest, so mutated images reach the
Form checks and filters. Never used by the production path (check.py has no flag for it).

Also caches the KPagesPinned and KPagesProbes proof checks across a test run: a success marker
keyed by sha256 of the module's import closure and the ./form binary. Production check.py checks
every time."""
import hashlib
import os
from pathlib import Path
import sys
import tempfile

import check


def cached(module, check_fn):
    def run():
        h = hashlib.sha256(check.closure_text(module).encode())
        h.update((check.ROOT / 'form').read_bytes())
        marker = Path(os.environ.get('JCODE_SCRATCH_DIR') or tempfile.gettempdir()) / f'kp-{module.stem}-{h.hexdigest()}.ok'
        if marker.exists():
            return True
        ok = check_fn()
        if ok:
            marker.touch()
        return ok
    return run


if __name__ == '__main__':
    check.PINNED_PROOF = cached(check.PINNED, check.pinned_proof_checks)
    check.PROBES_PROOF = cached(check.PROBES, check.probes_proof_checks)
    sys.exit(check.main(skip_envelope=True))
