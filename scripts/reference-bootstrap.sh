#!/usr/bin/env bash
# Independent RV64/QEMU reference path, never the development build driver.
set -euo pipefail
cd "$(dirname "$0")/.."
reference=false
if [[ ${1:-} == --check-reference ]]; then reference=true; shift; fi
if (( $# > 1 )) || [[ ${1:-} == -* ]]; then
  echo 'usage: bootstrap.sh [--check-reference] [output-directory]' >&2; exit 2
fi
if (( $# )); then
  mkdir -p "$1"
  O=$(mktemp -d "$1/build.XXXXXXXX")
else
  O=$(mktemp -d)
fi
trap 'rm -rf "$O"' EXIT
sha256sum -c bootstrap/native.sha256
scripts/native-build.py --unverified --reference bootstrap/native.elf bootstrap/native.form "$O/native2.elf" bootstrap/native.elf
cmp bootstrap/native.elf "$O/native2.elf"
scripts/native-build.py --unverified --reference bootstrap/native.elf bootstrap/native.form "$O/native3.elf" "$O/native2.elf"
cmp "$O/native2.elf" "$O/native3.elf"
scripts/native-build.py --unverified --reference bootstrap/seed.elf bootstrap/pipeline.form "$O/pipeline.elf" "$O/native3.elf"
cmp bootstrap/seed.elf "$O/pipeline.elf"
echo 'RV64 compiler: seed == native2 == native3'
python3 scripts/check-form-bootstrap.py "$O/native3.elf"
scripts/native-build.py --unverified --kind form bootstrap/pipeline.form "$O/compiler2.bin" "$O/native3.elf"
digest=$(cat bootstrap/compiler.sha256)
[[ $digest =~ ^[0-9a-f]{64}$ ]] || { echo 'invalid compiler digest' >&2; exit 1; }
(cd "$O" && printf '%s  compiler2.bin\n' "$digest" | sha256sum --check)
python3 scripts/native-replay.py --replay "$O/compiler2.bin" bootstrap/pipeline.form "$O/compiler3.bin" "$O/native3.elf"
cmp "$O/compiler2.bin" "$O/compiler3.bin"
python3 scripts/native-replay.py --replay "$O/compiler3.bin" bootstrap/stage1.form "$O/stage2.bin" "$O/native3.elf"
digest=$(cat bootstrap/stage2.sha256)
[[ $digest =~ ^[0-9a-f]{64}$ ]] || { echo "invalid stage2 digest" >&2; exit 1; }
(cd "$O" && printf '%s  stage2.bin\n' "$digest" | sha256sum --check)
scripts/native-build.py --unverified --kind serialized bootstrap/stage1.form "$O/stage1.ser" "$O/native3.elf"
python3 scripts/native-replay.py --serialized "$O/stage2.bin" "$O/stage1.ser" "$O/stage3.bin" "$O/native3.elf"
cmp "$O/stage2.bin" "$O/stage3.bin"
if $reference; then
  # Reconstruct the host before executing it, then compare all eight target
  # outputs including the serialization and both separate ISA fixed points.
  python3 scripts/check-linux-seed.py "$O/native3.elf"
  python3 scripts/check-rv64-kit.py
  python3 scripts/test-parse-native.py
  python3 scripts/test-term-native.py
  python3 scripts/test-form-source.py
  python3 scripts/test-verified-default.py
  python3 scripts/test-rv64-link.py
  python3 scripts/test-x64-link.py
  python3 scripts/test-reflected-copy.py "$O/native3.elf"
  python3 scripts/test-simd-native.py
  ./form --bootstrap "$O/host"
  for artifact in native2.elf native3.elf pipeline.elf compiler2.bin compiler3.bin stage1.ser stage2.bin stage3.bin; do
    cmp "$O/$artifact" "$O/host/$artifact"
  done
  ./form --audit
  python3 scripts/bootstrap-controls.py "$O/stage2.bin"
  python3 scripts/bootstrap-controls.py --text "$O/compiler3.bin"
  bash scripts/compiler-rejection.sh
  ref=$(mktemp -d "$O/reference.XXXXXXXX")
  lake exe bootstrap "$ref"
  mapfile -t evidence < <(sed -n 's/^import \(FormLang\..*\)/\1/p' scripts/NativeAudit.lean)
  lake build "${evidence[@]}"
  lake env lean scripts/NativeAudit.lean
  python3 scripts/test-machine-code.py
  # Independent replays use the just-audited source, proof and receipt modules.
  python3 scripts/test-term-replay.py
  python3 scripts/test-logic-replay.py
  python3 scripts/test-proof-replay.py
  lake build +FormLang.Experiments.RuntimeReleaseDemo
  lake env lean scripts/ReleaseWitness.lean
  python3 scripts/test-portable-release.py
  lake exe nativeSafeCheck "$O/native2.elf" "$O/native3.elf"
  lake env lean --run scripts/NativeSeed.lean "$ref"
  cmp "$ref/native.txt" bootstrap/native.form
  cmp "$ref/native.elf" "$O/native3.elf"
  scripts/native-build.py --unverified --kind form bootstrap/native.form "$O/native.bin" "$O/native3.elf"
  python3 scripts/bootstrap-rebuild.py --self-trace "$O/native.bin" bootstrap/native.form "$O/trace.elf"
  cmp "$O/trace.elf" "$O/native3.elf"
  python3 scripts/native-artifact.py --test
  python3 scripts/test-native-io.py
  python3 scripts/test-compile-image.py
  lake env lean --run FormLang/Stage2/NativeLiteralCheck.lean
  lake env lean --run FormLang/Stage2/NativeElfCheck.lean
  lake env lean --run scripts/NativeProbes.lean "$ref/probes"
  python3 scripts/test-native-bootstrap.py "$O/native3.elf" "$ref/probes"
  lake build FormLang.Stage2.PrefixCheck FormLang.Stage2.SysRecords FormLang.Sys.{CallBound,Data,Arena,Wp,WpCtl,ByteMem,Examples}
  lake env lean scripts/BootstrapAudit.lean
  lake env lean --run scripts/SysCanonical.lean
  python3 scripts/test-form-prefix.py "$O/compiler3.bin"
  cmp bootstrap/seed.elf "$ref/seed.elf"
  cmp bootstrap/stage1.form "$ref/stage1.txt"
  cmp bootstrap/pipeline.form "$ref/pipeline.txt"
  cmp "$O/compiler3.bin" "$ref/compiler.bin"
  cmp "$O/stage1.ser" "$ref/stage1.ser"
  cmp "$O/stage2.bin" "$ref/expected.bin"
  echo 'Reference: seed, text, serialized input, image and proof audit OK'
fi
(cd "$O" && sha256sum native2.elf native3.elf compiler2.bin compiler3.bin stage1.ser stage2.bin stage3.bin)
if (( $# )); then
  for f in "$O"/*; do mv -T "$f" "$1/${f##*/}"; done
fi
echo 'Development bootstrap: RV64 and Form ISA fixed points (not release certification)'
