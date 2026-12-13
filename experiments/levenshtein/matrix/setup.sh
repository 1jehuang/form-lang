#!/usr/bin/env bash
# Provision only in an explicit cache directory and a Docker image.
set -euo pipefail
cd "$(dirname "$0")"
cache=${1:?provide absolute cache path}
[[ $cache = /* ]] || { echo 'expected absolute cache path' >&2; exit 2; }
rev=48fce55eef1aab3d88cbc969ae0824d6fca31fcc
mkdir -p "$cache/tools"
if [[ ! -e $cache/languages ]]; then
  git init -q "$cache/languages"
  git -C "$cache/languages" fetch --depth 1 https://github.com/bddicken/languages.git "$rev"
  git -C "$cache/languages" checkout -q --detach FETCH_HEAD
fi
[[ $(git -C "$cache/languages" rev-parse HEAD) = "$rev" ]]
uv pip install --target "$cache/tools" ziglang==0.14.1
npm install --prefix "$cache/tools" --ignore-scripts --no-audit --no-fund @oven/bun-linux-x64@1.4.5
docker build -t form-lev-tools:24.04 - < Dockerfile
mk=mk-0.12.0-x86_64-linux
archive="$cache/$mk.tar.gz"
if [[ ! -e $archive ]]; then
  curl -fLsS "https://github.com/zerodayokay/Mk-Lang/releases/download/v0.12.0/$mk.tar.gz" -o "$archive"
fi
echo "d8108134c437c71c2d051f84a2f1eb3148add4f41c8b73749aaa4a00cd92244f  $archive" | sha256sum -c -
tar -xzf "$archive" -C "$cache/tools"
