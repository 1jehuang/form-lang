#!/usr/bin/env bash
# Form ISA output of the same native compiler used for ELF self-reproduction.
set -euo pipefail
exec python3 "$(dirname "$0")/native-build.py" --kind form "$@"
