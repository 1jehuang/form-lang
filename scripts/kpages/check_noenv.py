"""TEST ONLY: check.py without the envelope digest, so mutated images reach the
Form filters and legacy checks. Never used by the production path (check.py has no flag for it)."""
import sys
from check import main

if __name__ == '__main__':
    sys.exit(main(skip_envelope=True))
