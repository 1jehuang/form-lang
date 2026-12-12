# Freestanding x86-64 carve smoke test

Run `scripts/form-boot-x64.sh path/to/form_carve.o` with Bash, GNU binutils,
coreutils, grep and `qemu-system-x86_64` (TCG). To generate the object from
this checkout, run from the project root:

```sh
lake build FormLang.Sys.KCarve FormLang.Backend.X64
d=$(mktemp -d)
cat > "$d/Emit.lean" <<'LEAN'
import FormLang.Sys.KCarve
import FormLang.Backend.X64
open FormLang FormLang.Isa FormLang.Sys

def main (args : List String) : IO Unit := do
  match Backend.X64.object "form_carve" (compile (gen KCarve.carve)) with
  | .ok obj => IO.FS.writeBinFile args.head! obj
  | .error e => throw (IO.userError e)
LEAN
lake env lean --run "$d/Emit.lean" "$d/form_carve.o"
scripts/form-boot-x64.sh "$d/form_carve.o"
```

The runner trusts the supplied ELF64 object. It links it at boot-image build
time, then converts the linked image to an ELF32 container for QEMU's
Multiboot loader. Assembly enters long mode with a 2 MiB identity map,
sets up a stack and COM1, supplies fixed inputs, checks results and exits.
No guest OS, Rust, host execution of the object or fallback allocator is used.
Only the emitted Sys routine decides fit and writes allocator state.

SysV `rdi, rsi, rdx, rcx, r8` hold five u64s: cursor word index, remaining
word index, requested bytes, output word index, flag word index. Each index
is a distinct aligned physical pointer shifted right by three (base zero).
Cursor and output **values** are byte addresses. The 64-byte arena has a
representable exclusive end. The test checks all four words after each call:
24 bytes fit, 41 must fail without changing cursor, remaining or output,
then 40 consume the rest. It does not test payload access or prove the boot
code, toolchain, hardware or behavior on arbitrary inputs.

Success requires both `FORM BOOT PASS` on serial and QEMU debug-exit status
33. A mismatch emits `FORM BOOT FAIL` and status 35. A timeout or reset also
fails the runner.
