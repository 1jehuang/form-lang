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
