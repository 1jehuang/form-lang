#!/usr/bin/env bash
# Development source -> Form compiler -> runtime Sys native encoder -> RV64.
# The monitor/ELF shell remains host-generated. Not native self-reproduction.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )); then echo 'usage: check-native-compiler.sh [output-directory]' >&2; exit 2; fi
out=${1:-$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/native-compiler.XXXXXXXX")}
mkdir -p -- "$out"
lake build FormLang.Stage2.NativeProof FormLang.Stage2.Bootstrap
lake env lean --run scripts/NativeCompiler.lean test "$out/differential"
lake env lean --run scripts/NativeCompiler.lean source "$out/source.txt"
scripts/compile-image.sh "$out/source.txt" "$out/source.form"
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
