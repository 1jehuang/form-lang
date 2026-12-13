#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build FormLang.Backend.X64RetirePair
lake env lean --run scripts/kresetlow/check.lean
