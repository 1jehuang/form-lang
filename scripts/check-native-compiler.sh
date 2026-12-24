#!/usr/bin/env bash
# Development source -> Form compiler -> runtime Sys native encoder -> RV64.
# The monitor/ELF shell remains host-generated. Not native self-reproduction.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo 'usage: check-native-compiler.sh [output-directory]' >&2; exit 2; fi
out=${1:-$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/native-compiler.XXXXXXXX")}
mkdir -p -- "$out"
python3 -B scripts/check-native-encoding.py
# Remaining legacy translator and relocation cross-checks.
lake build FormLang.Stage2.NativeReject FormLang.Stage2.Bootstrap FormLang.Stage2.SysReloc FormLang.KernelLevelFrame FormLang.KernelLevelRamOps
python3 -B scripts/test-kernel-level.py
python3 -B scripts/test-kernel-level-ram.py
lake env lean --run scripts/Rv64Reloc.lean
lake env lean --run scripts/NativeCompiler.lean test "$out/differential"
lake env lean --run scripts/NativeCompiler.lean source "$out/source.txt"
# Raw translator fixture; compare its output with the independent encoder below.
scripts/compile-image.sh --unverified "$out/source.txt" "$out/source.form"
lake env lean --run scripts/NativeCompiler.lean translate "$out/source.form" "$out/translated"
cmp "$out/differential/payload.rv32" "$out/translated/payload.rv32"
lake env lean --run scripts/NativeCompiler.lean check-qemu "$out/translated"
lake env lean --run scripts/NativeCompiler.lean translator-elf "$out/source.form" "$out/encoder"
python3 scripts/run-native-translator.py "$out/encoder/translator.elf" "$out/source.form" "$out/native.rv32"
cmp "$out/native.rv32" "$out/translated/payload.rv32"
python3 - "$out" <<'PY'
from pathlib import Path
import struct, subprocess, sys
p = Path(sys.argv[1])
source = (p/'source.form').read_bytes()
# Preserve the trusted monitor/ELF envelope, taking payload words only from
# the actual native translator run. Equality was checked above, not assumed.
shell = (p/'translated/payload.elf').read_bytes()
native = (p/'native.rv32').read_bytes()
if shell[0x5000:] != native:
    raise SystemExit('native payload offset disagrees with host envelope')
(p/'native-payload').mkdir(exist_ok=True)
(p/'native-payload/payload.elf').write_bytes(shell[:0x5000] + native)
cases = {
    'partial-byte': source[:-1],
    'partial-record': source[:-8],
    'bad-opcode': struct.pack('<4Q', 99, 0, 0, 0),
    'bad-after-valid': source[:32] + struct.pack('<4Q', 99, 0, 0, 0),
    'overlap': source[:32] * 2049,
}
for name, data in cases.items():
    f, output = p/(name+'.form'), p/name
    f.write_bytes(data)
    output.mkdir(exist_ok=True)
    sentinel = output/'payload.rv32'
    sentinel.write_bytes(b'preserve prior artifact')
    r = subprocess.run(['lake','env','lean','--run','scripts/NativeCompiler.lean',
                        'translate',str(f),str(output)],capture_output=True,text=True)
    expected = ('complete four-word' if name.startswith('partial') else
                'overlaps output' if name == 'overlap' else 'partial output not published')
    if r.returncode == 0 or expected not in r.stderr+r.stdout:
        raise SystemExit(f'{name}: did not reject correctly: {r.stdout}{r.stderr}')
    if sentinel.read_bytes() != b'preserve prior artifact' or (output/'payload.elf').exists():
        raise SystemExit(f'{name}: published invalid output')
    print('PASS native publication guard:',name)
# One unchanged translator must take its count at runtime, including zero
# and the last complete record before the output region.
translator = p/'encoder/translator.elf'
original = translator.read_bytes()
for count in (0, 1, 7, 2048):
    f = p/f'count-{count}.form'
    target = p/f'count-{count}.rv32'
    f.write_bytes(struct.pack('<4Q', 5, 0, 0, 0) * count)
    subprocess.run([sys.executable, 'scripts/run-native-translator.py',
                    translator, f, target], check=True)
    if target.read_bytes() != struct.pack('<I', 0x12000073)*count + struct.pack('<I', 0x73):
        raise SystemExit(f'wrong runtime-count output for {count} records')
    if translator.read_bytes() != original:
        raise SystemExit('translator ELF changed between source sizes')
for name in ('partial-byte', 'partial-record', 'overlap'):
    target = p/f'count-{name}.rv32'
    target.write_bytes(b'prior')
    r = subprocess.run([sys.executable, 'scripts/run-native-translator.py', translator,
                        p/(name+'.form'),target], capture_output=True)
    if not r.returncode or b'framing or count invalid' not in r.stderr or target.read_bytes() != b'prior':
        raise SystemExit(f'bad runtime count was not rejected: {name}')
print('PASS single native translator ELF: 0, 1, 7, 2048 records and framing controls')
# Actual native code rejects both initial and later unsupported opcodes.
for index in (0, 1):
    mutant = bytearray(source)
    mutant[32*index:32*index+8] = struct.pack('<Q', 99)
    f = p/f'native-bad-{index}.form'
    f.write_bytes(mutant)
    target = p/f'native-bad-{index}.rv32'
    target.write_bytes(b'preserve prior artifact')
    subprocess.run([sys.executable, 'scripts/run-native-translator.py',
                    str(p/'encoder/translator.elf'),str(f),str(target),'--reject'],check=True)
    if target.read_bytes() != b'preserve prior artifact':
        raise SystemExit('native reject path published a partial image')
PY
lake env lean --run scripts/NativeCompiler.lean check-qemu "$out/native-payload"
printf 'PASS native source-to-payload development path: %s\n' "$out"
