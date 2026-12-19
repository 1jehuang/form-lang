#!/usr/bin/env bash
# Rehearse approval and refusal at the release boundary, never edit the
# checkout's registry. The vertical test builds a local clone of HEAD.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build +FormLang.Sys.Release +FormLang.Stage2.HostPacking \
  +FormLang.Experiments.ReleaseAdd +FormLang.Experiments.RuntimeReleaseDemo
lake env lean scripts/ReleaseWitness.lean
python3 scripts/check-proof.py scripts/ReleaseSurfaces.lean
python3 scripts/test-release-form.py
python3 scripts/test-portable-release.py
python3 scripts/test-runtime-release.py
python3 scripts/test-runtime-publish.py
python3 scripts/test-levenshtein-release.py
python3 scripts/test-vertical-release.py
