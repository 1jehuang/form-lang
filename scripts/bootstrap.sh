#!/bin/sh
# Compatibility launcher. The build command itself is ./form --bootstrap DIR.
set -eu
cd "$(dirname "$0")/.."
if [ "${1:-}" = --check-reference ]; then
    exec scripts/reference-bootstrap.sh "$@"
fi
if [ "$#" -gt 1 ]; then
    echo 'usage: bootstrap.sh [--check-reference] [output-directory]' >&2
    exit 2
fi
case ${1:-} in -*) echo 'expected an output directory' >&2; exit 2 ;; esac
if [ "$#" = 1 ] && [ ! -e "$1" ]; then
    exec ./form --bootstrap "$1"
fi
# Historical callers may pass an existing directory or request a temporary
# build. In both cases the actual gate requires a fresh, private directory.
if [ "$#" = 1 ]; then
    work=$(mktemp -d "$1/build.XXXXXXXX")
else
    work=$(mktemp -d)
fi
trap 'rm -rf -- "$work"' EXIT
./form --bootstrap "$work/out"
if [ "$#" = 1 ]; then
    for f in "$work/out"/*; do mv -T -- "$f" "$1/${f##*/}"; done
fi
