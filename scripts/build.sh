#!/bin/sh
# Legacy positional interface. The Form host owns compilation and publication.
set -eu
if [ "$#" -lt 4 ] || [ "$#" -gt 5 ]; then
  echo 'usage: scripts/build.sh SRC OUT form-isa/TASK/TIMING-PROFILE MODULE.certificate [SEED]' >&2
  echo 'For an uncertified development image use ./form --kind form SRC IMAGE instead.' >&2
  exit 2
fi
case $1 in /*) src=$1 ;; *) src=$PWD/$1 ;; esac
case $2 in /*) dst=$2 ;; *) dst=$PWD/$2 ;; esac
if [ -n "${5:-}" ]; then
  case $5 in /*) seed=$5 ;; *) seed=$PWD/$5 ;; esac
  set -- --profile "$3" --certificate "$4" --rv64-seed "$seed"
else
  set -- --profile "$3" --certificate "$4"
fi
cd "$(dirname "$0")/.."
exec ./form --build "$src" "$dst" "$@"
