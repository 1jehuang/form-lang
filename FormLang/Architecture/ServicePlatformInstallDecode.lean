import FormLang.Architecture.BootIDT

namespace FormLang.Architecture.ServicePlatformInstallDecode

/-- Register numbers are encoding bits. Branch operands are magnitudes from next IP. -/
inductive Op where
  | mov (r imm : Nat)
  | lods
  | call (disp : Nat)
  | loop (back : Nat)
  | lidt (addr : Nat)
  | store (r off : Nat)
  | selector (off v : Nat)
  | shr (n : Nat)
  | add (n : Nat)
  | ret
  deriving DecidableEq

private def word (a b : UInt8) := a.toNat + 256 * b.toNat
private def dword (a b c d : UInt8) := word a b + 65536 * word c d

/-- Only paired installation forms, with forward CALL and backward LOOP.
Memory offsets and ADD immediates must be nonnegative. -/
def decode : List UInt8 → Option (Op × Nat)
  | 0xad :: _ => some (.lods, 1)
  | 0xc3 :: _ => some (.ret, 1)
  | 0xe2 :: b :: _ => if b.toNat ≥ 128 then some (.loop (256 - b.toNat), 2) else none
  | 0x66 :: 0x89 :: 0x07 :: _ => some (.store 0 0, 3)
  | 0x66 :: 0x89 :: 0x47 :: o :: _ =>
    if o.toNat < 128 then some (.store 0 o.toNat, 4) else none
  | 0x66 :: 0x89 :: 0x57 :: o :: _ =>
    if o.toNat < 128 then some (.store 2 o.toNat, 4) else none
  | 0x66 :: 0xc7 :: 0x47 :: o :: a :: b :: _ =>
    if o.toNat < 128 then some (.selector o.toNat (word a b), 6) else none
  | 0xc1 :: 0xe8 :: n :: _ => some (.shr n.toNat, 3)
  | 0x48 :: 0x83 :: 0xc7 :: n :: _ => if n.toNat < 128 then some (.add n.toNat, 4) else none
  | 0x0f :: 1 :: 0x1c :: 0x25 :: a :: b :: c :: d :: _ =>
    if d.toNat < 128 then some (.lidt (dword a b c d), 8) else none
  | op :: a :: b :: c :: d :: _ =>
    let v := dword a b c d
    match op with
    | 0xe8 => if 0 < v ∧ d.toNat < 128 then some (.call v, 5) else none
    | 0xb8 | 0xb9 | 0xba | 0xbe | 0xbf => some (.mov (op.toNat - 0xb8) v, 5)
    | _ => none
  | _ => none

theorem setup (tail : List UInt8) :
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 0) = some (.mov 7 0x102000, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 5) = some (.mov 6 0x100d14, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 10) = some (.mov 1 32, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 15) = some (.lods, 1) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 16) = some (.mov 2 0x8e00, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 21) = some (.call 142, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 26) = some (.loop 13, 2) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 28) = some (.mov 0 0x100223, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 33) = some (.call 130, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 38) = some (.mov 7 0x102800, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 43) = some (.mov 0 0x100229, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 48) = some (.mov 2 0xee00, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 53) = some (.call 110, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 58) = some (.mov 0 0x100232, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 63) = some (.call 100, 5) ∧
    decode ((PairedImage.idtSetup.data.toList ++ tail).drop 68) = some (.lidt 0x1010ae, 8) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem writer (tail : List UInt8) :
    decode ((PairedImage.gateWriter.data.toList ++ tail).drop 0) = some (.store 0 0, 3) ∧
    decode ((PairedImage.gateWriter.data.toList ++ tail).drop 3) = some (.selector 2 8, 6) ∧
    decode ((PairedImage.gateWriter.data.toList ++ tail).drop 9) = some (.store 2 4, 4) ∧
    decode ((PairedImage.gateWriter.data.toList ++ tail).drop 13) = some (.shr 16, 3) ∧
    decode ((PairedImage.gateWriter.data.toList ++ tail).drop 16) = some (.store 0 6, 4) ∧
    decode ((PairedImage.gateWriter.data.toList ++ tail).drop 20) = some (.add 16, 4) ∧
    decode ((PairedImage.gateWriter.data.toList ++ tail).drop 24) = some (.ret, 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end FormLang.Architecture.ServicePlatformInstallDecode
