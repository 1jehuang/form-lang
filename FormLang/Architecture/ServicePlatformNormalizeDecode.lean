import FormLang.Architecture.BootGate

namespace FormLang.Architecture.ServicePlatformNormalizeDecode

inductive Op where
  | push (v : Nat)
  | jump (d : Nat)
  deriving DecidableEq

/-- Decode one stub instruction. The jump operand is relative to the next
instruction. A clear sign bit keeps each signed immediate nonnegative. -/
def decode : List UInt8 → Option (Op × Nat)
  | 0x6a :: v :: _ => if v.toNat < 128 then some (.push v.toNat, 2) else none
  | 0x68 :: a :: b :: c :: d :: _ =>
    if d.toNat < 128 then
      some (.push (a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))), 5)
    else none
  | 0xeb :: d :: _ => if d.toNat < 128 then some (.jump d.toNat, 2) else none
  | _ => none

theorem sites (tail : List UInt8) :
    decode (0x6a :: 0 :: tail) = some (.push 0, 2) ∧
    decode (0x68 :: 0x80 :: 0 :: 0 :: 0 :: tail) = some (.push 128, 5) ∧
    decode (0x68 :: 0x81 :: 0 :: 0 :: 0 :: tail) = some (.push 129, 5) ∧
    decode (0xeb :: 7 :: tail) = some (.jump 7, 2) ∧
    decode (0xfc :: tail) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem width {xs op n} (ok : decode xs = some (op, n)) : 0 < n ∧ n ≤ xs.length := by
  unfold decode at ok
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    cases ok
    simp

end FormLang.Architecture.ServicePlatformNormalizeDecode
