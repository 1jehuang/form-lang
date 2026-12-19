#!/bin/sh
# Compatibility only. Passing an explicit RV64 seed selects the QEMU oracle.
set -eu
here=$(dirname "$0")
# Keep the compatibility order [--unverified] SOURCE OUTPUT [RV64-SEED].
# Never infer permission to compile raw code from the presence of a seed.
seed=3
if [ "${1-}" = --unverified ]; then seed=4; fi
if [ "$#" = "$seed" ]; then
    exec python3 "$here/native-build.py" --kind form "$@"
fi
exec "$here/../form" --kind form "$@"
