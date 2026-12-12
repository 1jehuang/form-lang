#!/usr/bin/env bash
# Lean-free build: text -> front -> stage1 (seed ELF on QEMU RV64) -> Isa image.
#   scripts/compile-image.sh SRC.txt OUT.bin [SEED.elf]
# OUT.bin is `assemble (compile s)` as 8-byte little-endian words.
set -euo pipefail
src=$1 out=$2 seed=${3:-$(dirname "$0")/../bootstrap/seed.elf}
Q=${QEMU:-$(command -v qemu-system-riscv64 || echo ~/.local/qemu-rv/usr/bin/qemu-system-riscv64)}
# Fixed layout (Backend.Rv64.wordPA of Front.TXT, SelfHost.OUT, Stage2.LENW).
TXT_PA=0x82400000 OUT_PA=0x83000000 LENW_PA=0x82FFFFF8 OUT=0x200000
w=$(mktemp -d "${JCODE_SCRATCH_DIR:-${TMPDIR:-/tmp}}/compile-image.XXXXXXXX")
qp=''
trap 'if [[ -n $qp ]]; then kill "$qp" 2>/dev/null || true; fi; rm -rf -- "$w"' EXIT
# One character per 8-byte word, then a 0 terminator.
python3 -c 'import sys,struct; d=open(sys.argv[1],"rb").read()
if 0 in d or not len(d) < 0x80000:
    sys.exit("invalid compiler text span: embedded NUL or input reaches IN")
open(sys.argv[2],"wb").write(b"".join(struct.pack("<Q",c) for c in d+b"\0"))' "$src" "$w/txt.bin"
"$Q" -M virt -m 256M -bios none -display none -serial "file:$w/uart" -no-shutdown \
  -monitor "unix:$w/mon,server,nowait" -kernel "$seed" \
  -device "loader,file=$w/txt.bin,addr=$TXT_PA,force-raw=on" & qp=$!
for _ in $(seq 600); do grep -q '\[rv64\]' "$w/uart" 2>/dev/null && break; sleep 0.1; done
grep -q 'instret=' "$w/uart" || { echo "build: seed did not halt cleanly:"; cat "$w/uart"; exit 1; }
mon() { python3 -c 'import socket,sys,time
s=socket.socket(socket.AF_UNIX); s.connect(sys.argv[1]); time.sleep(0.2); s.recv(65536)
s.sendall((sys.argv[2]+"\n").encode()); time.sleep(0.5); r=s.recv(65536).decode(errors="replace"); ("rror" in r or "nvalid" in r) and sys.exit(r[-300:])' "$w/mon" "$1"; }
mon "pmemsave $LENW_PA 8 \"$w/len.bin\""
end=$(python3 -c 'import struct,sys
end=struct.unpack("<Q",open(sys.argv[1],"rb").read())[0]
size=len(open(sys.argv[2],"rb").read())
if not 0x200000 <= end <= 0x200000+4*size or (end-0x200000)%4:
    sys.exit("invalid compiler output cursor")
print(end)' "$w/len.bin" "$src")
n=$(( (end - OUT) * 8 ))
if (( n == 0 )); then
    # A 0 is a valid empty image. QEMU pmemsave need not accept a zero span.
    : > "$w/img.bin"
else
    mon "pmemsave $OUT_PA $n \"$w/img.bin\""
fi
mon quit || true
cp "$w/img.bin" "$out"
echo "build: $src -> $out ($((n / 8)) words, $(sed -n 's/.*instret=//p' "$w/uart" | tr -d '\r') RV64 instructions)"
