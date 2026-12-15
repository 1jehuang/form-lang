#!/bin/sh
# Compatibility only. Passing an explicit RV64 seed selects the QEMU oracle.
set -eu
here=$(dirname "$0")
if [ "$#" = 3 ]; then
    exec python3 "$here/native-build.py" --kind form "$@"
fi
exec "$here/../form" --kind form "$@"
