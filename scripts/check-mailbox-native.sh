#!/usr/bin/env bash
# Offline differential check only. Runs generated Form objects on the host.
# Vectors and images come from FormLang/MailVectors.form (the ported act and
# deEncode, run under ./form --filter in parallel chunks). No lake.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C
src=scripts/proof-witness/native
d=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/mail-native.XXXXXXXX")
trap 'rm -rf -- "$d"' EXIT
start=$(date +%s.%N)

# gen FORMFILE OUTDIR: Lean MailVectors.main stream as OUTDIR/{vectors,images}.
# Histories of 97, 19 and 5 rounds. Each seeded chunk prints its start Dev
# ("seed ..." line) and the chain check demands that it equal the previous
# chunk's final state line, so the result is one continuous run of act from
# the history's initial Words.
gen() {
  python3 -B - "$1" "$2" <<'PY'
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
form, d = sys.argv[1], sys.argv[2]
# Histories 0 and 1 run one round per chunk from seeds. History 2 ends
# rounds with pending packets (not seedable), so it is one 5-round chunk.
# Part p of a chunk carries the image of its event p only (output bytes live
# as unary Nats on the --filter heap); the text is in every part.
spans = [(h, r, 1) for h, n in ((0, 97), (1, 19)) for r in range(n)] + [(2, 0, 5)]
chunks = [s + (p,) for s in spans for p in range(12 * s[2])]
def run(c):
    path = os.path.join(d, 'in.%d.%d.%d' % (c[0], c[1], c[3]))
    with open(path, 'wb') as f: f.write(bytes(c))
    r = subprocess.run(['./form', '--filter', form, path], capture_output=True)
    if r.returncode: sys.exit('chunk %s: %s' % (c, r.stderr.decode()[-400:]))
    return r.stdout
def parse(c, o):
    j = o.index(b'\n') + 1; head, i, text, ims = o[:j], j, bytearray(), []
    while i < len(o):
        j = o.index(b'\n', i) + 1; line = o[i:j]; text += line; i = j
        if line.startswith(b'state '):
            if text.count(b'state ') - 1 == c[3]:
                if i + 606 > len(o): sys.exit('chunk %s: short image' % (c,))
                ims.append(o[i:i + 606]); i += 606
    if text.count(b'state ') != 12 * c[2] or len(ims) != 1: sys.exit('chunk %s: bad shape' % (c,))
    return head, bytes(text), ims[0]
outs = dict(zip(chunks, ThreadPoolExecutor(os.cpu_count()).map(run, chunks)))
v, im, prev = bytearray(), bytearray(), None
for s in spans:
    ps = [parse(s + (p,), outs[s + (p,)]) for p in range(12 * s[2])]
    h0, t0 = ps[0][0], ps[0][1]
    if any((q[0], q[1]) != (h0, t0) for q in ps): sys.exit('chunk %s: parts disagree' % (s,))
    if s[1] == 0:
        if not h0.startswith(b'init '): sys.exit('chunk %s: no init line' % (s,))
        v += h0
    elif not h0.startswith(b'seed ') or b'state ' + h0[5:] != prev:
        sys.exit('chunk %s: seed %r does not continue %r' % (s, h0, prev))
    v += t0
    for q in ps: im += q[2]
    prev = t0[t0.rindex(b'state '):]
open(os.path.join(d, 'vectors'), 'wb').write(v)
open(os.path.join(d, 'images'), 'wb').write(im)
print('%d chunks, %d events' % (len(chunks), len(im) // 606))
PY
}

# bsLen on Lean's longest packet (268 bytes) fits the --filter budget.
printf '' >"$d/empty"
[[ $(./form --filter FormLang/MailLenBudget.form "$d/empty") == 100001100 ]]
gen FormLang/MailVectors.form "$d"
[[ $(wc -c <"$d/images") == $((1452 * 606)) ]]
gent=$(date +%s.%N)
if [[ -n ${MAIL_VECTORS_KEEP:-} ]]; then cp "$d/vectors" "$d/images" "$MAIL_VECTORS_KEEP/"; fi
python3 -B scripts/kernel/objects.py "$d" Reset Invoke
flags=(-std=c11 -O2 -Wall -Wextra -Werror)
cc "${flags[@]}" -ffreestanding -fno-stack-protector -mno-red-zone -mgeneral-regs-only \
   -c "$src/mailbox.c" -o "$d/mailbox.o"
ld -r -z noexecstack -o "$d/pilot.o" "$d"/{mailbox,invoke,reset}.o
nm -u "$d/pilot.o" >"$d/undefined"
if [[ -s $d/undefined ]]; then cat "$d/undefined" >&2; exit 1; fi
cc "${flags[@]}" -Wl,-z,noexecstack "$src/replay.c" "$d/pilot.o" -o "$d/replay"
timeout 20s "$d/replay" "$d/images" <"$d/vectors"
cc "${flags[@]}" "$src/faults.c" "$d/mailbox.o" -o "$d/faults"
timeout 10s "$d/faults"
cc "${flags[@]}" -Wl,-z,noexecstack "$src/serial_faults.c" "$d/pilot.o" -o "$d/serial_faults"
timeout 20s "$d/serial_faults"
# Keep the checker honest: perturb the first expected slot count.
sed '0,/^state /s/^state [0-9]* /state 18446744073709551615 /' "$d/vectors" >"$d/bad"
if timeout 20s "$d/replay" "$d/images" <"$d/bad" >"$d/log" 2>&1; then exit 1; fi
grep -q '^event 1: expected ' "$d/log"
# Flip a padding byte of the unused second slot in the first image.
cp "$d/images" "$d/bad.images"
printf '\001' | dd of="$d/bad.images" bs=1 seek=605 conv=notrunc status=none
if timeout 20s "$d/replay" "$d/bad.images" <"$d/vectors" >"$d/log" 2>&1; then exit 1; fi
grep -q '^event 1: !memcmp(expected,' "$d/log"

# A mutant ported definition must be rejected: deEncode writes slot b
# before slot a. Regenerate the first chunk with the mutant and
# splice it into the stream. Either Form rejects the mutant's proofs or the
# native replay disagrees with it.
m=$d/mut; mkdir "$m"
cp -r FormLang "$m/FormLang"
python3 -B - "$m/FormLang/MailDeviceImage.form" <<'PY'
import sys
p = sys.argv[1]; s = open(p).read()
old = '  bsApp (wiEncode (Dev_words d)) (bsApp (slEncode (Dev_a d)) (slEncode (Dev_b d)))'
if s.count(old) != 1: sys.exit('deEncode anchor moved')
open(p, 'w').write(s.replace(old, '  bsApp (wiEncode (Dev_words d)) (bsApp (slEncode (Dev_b d)) (slEncode (Dev_a d)))'))
PY
printf '\000\000\001\000' >"$m/in"
if (cd "$m" && "$OLDPWD/form" --filter FormLang/MailVectors.form in) >"$m/out" 2>"$m/err"; then
  python3 -B - "$m/out" "$d" <<'PY'
import sys
o = open(sys.argv[1], 'rb').read(); d = sys.argv[2]; v = bytearray(); im = bytearray(); i = 0
while i < len(o):
    j = o.index(b'\n', i) + 1; line = o[i:j]; v += line; i = j
    if line.startswith(b'state ') and v.count(b'state ') == 1: im += o[i:i + 606]; i += 606
if len(im) != 606: sys.exit('mutant chunk: bad shape')
gv = open(d + '/vectors', 'rb').read(); gi = open(d + '/images', 'rb').read()
if gv[:len(v)] != bytes(v): sys.exit('mutant changed the vectors text')
open(d + '/mut.vectors', 'wb').write(gv)
open(d + '/mut.images', 'wb').write(bytes(im) + gi[len(im):])
PY
  if timeout 20s "$d/replay" "$d/mut.images" <"$d/mut.vectors" >"$d/log" 2>&1; then echo 'mutant deEncode accepted' >&2; exit 1; fi
  grep -q '^event 1: !memcmp(expected,' "$d/log"
  mutwhy='native replay'
else
  if ! grep -q 'failed type checking' "$m/err"; then tail -c 600 "$m/err" >&2; exit 1; fi
  mutwhy='Form type checking'
fi
# The old padded increment (nsucc) for bsLen must be rejected.
python3 -B - "$m/FormLang/ServicePumpCore.form" <<'PY'
import sys
p = sys.argv[1]; s = open(p).read()
old = '(fun (h : N) (t : BS) (r : N) => bsInc r)'
if s.count(old) != 1: sys.exit('bsLen anchor moved')
open(p, 'w').write(s.replace(old, '(fun (h : N) (t : BS) (r : N) => nsucc r)'))
PY
if (cd "$m" && "$OLDPWD/form" --check FormLang/MailLenBudget.form) >"$m/err" 2>&1; then echo 'padded bsLen accepted' >&2; exit 1; fi
if ! grep -qE '(val_bsLen|ml_len_canon) failed type checking' "$m/err"; then tail -c 600 "$m/err" >&2; exit 1; fi
end=$(date +%s.%N)
printf 'PASS: 1452 events from Form act/deEncode (%.0f s generate, %.0f s total), 606 bytes per event, modified counter, padding rejected, mutant deEncode rejected by %s, padded bsLen rejected. Host only.\n' \
  "$(awk "BEGIN{print $gent - $start}")" "$(awk "BEGIN{print $end - $start}")" "$mutwhy"
