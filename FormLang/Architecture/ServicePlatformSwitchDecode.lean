import FormLang.Architecture.ServicePlatformFirstSplit

namespace FormLang.Architecture.ServicePlatformSwitchDecode

inductive Op where
  | select (v : Nat)
  | jump (d : Nat)
  | publish (a : Nat)
  | load (d : Nat)
  | root
  | stack (d : Nat)
  | save (a : Nat)
  | lower (d : Nat)

private def le32 (a b c d : UInt8) : Nat :=
  a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))

private def positive (op : Nat → Op) (v limit len : Nat) (tail : List UInt8) :
    Option (Op × Nat × List UInt8) :=
  if 0 < v ∧ v < limit then some (op v, len, tail) else none

/-- Only the pinned operand forms, with positive signed fields and unsigned MOV immediate. -/
def decode : List UInt8 → Option (Op × Nat × List UInt8)
  | 0xb8 :: a :: b :: c :: d :: t => some (.select (le32 a b c d), 5, t)
  | 0xe9 :: a :: b :: c :: d :: t => positive .jump (le32 a b c d) 0x80000000 5 t
  | 0x48 :: 0x89 :: 0x04 :: 0x25 :: a :: b :: c :: d :: t =>
    positive .publish (le32 a b c d) 0x80000000 8 t
  | 0x48 :: 0x8b :: 0x48 :: d :: t => positive .load d.toNat 128 4 t
  | 0x0f :: 0x22 :: 0xd9 :: t => some (.root, 3, t)
  | 0x48 :: 0x8d :: 0xa0 :: a :: b :: c :: d :: t =>
    positive .stack (le32 a b c d) 0x80000000 7 t
  | 0x48 :: 0x89 :: 0x24 :: 0x25 :: a :: b :: c :: d :: t =>
    positive .save (le32 a b c d) 0x80000000 8 t
  | 0x48 :: 0x81 :: 0xec :: a :: b :: c :: d :: t =>
    positive .lower (le32 a b c d) 0x80000000 7 t
  | _ => none

theorem gate (tail : List UInt8) :
    decode (PairedImage.firstJob.data.toList ++ tail) =
      some (.select 0x109000, 5, PairedImage.firstJob.data.toList.drop 5 ++ tail) ∧
    decode (PairedImage.firstJob.data.toList.drop 5 ++ tail) = some (.jump 0x212, 5, tail) :=
  ⟨rfl, rfl⟩

theorem before (tail : List UInt8) :
    decode (ServicePlatformFirstSplit.before.data.toList ++ tail) =
      some (.publish 0x101128, 8, ServicePlatformFirstSplit.before.data.toList.drop 8 ++ tail) ∧
    decode (ServicePlatformFirstSplit.before.data.toList.drop 8 ++ tail) =
      some (.load 8, 4, ServicePlatformFirstSplit.before.data.toList.drop 12 ++ tail) ∧
    decode (ServicePlatformFirstSplit.before.data.toList.drop 12 ++ tail) = some (.root, 3, tail) :=
  ⟨rfl, rfl, rfl⟩

theorem after (tail : List UInt8) :
    decode (ServicePlatformFirstSplit.after.data.toList ++ tail) =
      some (.stack 16384, 7, ServicePlatformFirstSplit.after.data.toList.drop 7 ++ tail) ∧
    decode (ServicePlatformFirstSplit.after.data.toList.drop 7 ++ tail) =
      some (.save 0x1010c4, 8, ServicePlatformFirstSplit.after.data.toList.drop 15 ++ tail) ∧
    decode (ServicePlatformFirstSplit.after.data.toList.drop 15 ++ tail) = some (.lower 176, 7, tail) :=
  ⟨rfl, rfl, rfl⟩

end FormLang.Architecture.ServicePlatformSwitchDecode
