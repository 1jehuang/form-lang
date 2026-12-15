import FormLang.Architecture.ServicePlatformYieldText

namespace FormLang.Architecture.ServicePlatformSettleDispatchDecode
open BootByteWalk ServiceLoader

inductive Op where
  | result (a : Nat) | shr (r : Nat) | call (target : Nat)
  | reload (a : Nat) | test | jz (target : Nat)
  deriving DecidableEq

private def imm (a b c d : Nat) := a + 256 * (b + 256 * (c + 256 * d))

/-- Add a signed disp32 to a 64-bit base. -/
private def relative (base disp : Nat) :=
  (base + (if disp < 2^31 then disp else 2^64 + disp - 2^32)) % 2^64

private def decode (pc : Nat) (bs : List UInt8) : Option (Op × Nat) :=
  match bs.map UInt8.toNat with
  | 0xb9::a::b::c::d::_ => some (.result (imm a b c d), 5)
  | 0x48::0xc1::0xef::3::_ => some (.shr 7, 4)
  | 0x48::0xc1::0xee::3::_ => some (.shr 6, 4)
  | 0x48::0xc1::0xe9::3::_ => some (.shr 1, 4)
  | 0xe8::a::b::c::d::_ => some (.call (relative (pc+5) (imm a b c d)), 5)
  | 0x48::0x8b::4::0x25::a::b::c::d::_ => some (.reload (relative 0 (imm a b c d)), 8)
  | 0x48::0x85::0xc0::_ => some (.test, 3)
  | 0x0f::0x84::a::b::c::d::_ => some (.jz (relative (pc+6) (imm a b c d)), 6)
  | _ => none

def fetch (m : Bytes) (pc : Nat) : Option (Op × Nat) :=
  if 0x100310 ≤ pc ∧ pc < 0x100337 then decode pc (block m pc 8) else none

variable {m : Bytes}

private theorem site (txt : ServicePlatformYieldText.Text m) {pc n : Nat} {op : Op}
    (bounds : 0x100310 ≤ pc ∧ pc < 0x100337 ∧ pc+n ≤ 0x100337 ∧ n ≤ 8)
    (read : ∀ tail, decode pc (((PairedImage.callBytes.data.toList.drop (pc-0x100310)).take n)
      ++ tail) = some (op, n)) : fetch m pc = some (op, n) := by
  have cut : (block m pc 8).take n = ((block m 0x100310 39).drop (pc-0x100310)).take n := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, block, List.length_ofFn]; omega
    intro j _ _
    simp only [List.getElem_take, List.getElem_drop, block, List.getElem_ofFn]
    congr 1; omega
  rw [fetch, ite_eq_left ⟨bounds.1, bounds.2.1⟩, ← List.take_append_drop n (block m pc 8), cut, txt.call]
  exact read _

theorem sites (txt : ServicePlatformYieldText.Text m) :
    fetch m 0x100310 = some (.result 0x101130, 5) ∧
    fetch m 0x100315 = some (.shr 7, 4) ∧
    fetch m 0x100319 = some (.shr 6, 4) ∧
    fetch m 0x10031d = some (.shr 1, 4) ∧
    fetch m 0x100321 = some (.call 0x100640, 5) ∧
    fetch m 0x100326 = some (.reload 0x101130, 8) ∧
    fetch m 0x10032e = some (.test, 3) ∧
    fetch m 0x100331 = some (.jz 0x101044, 6) := by
  repeat' apply And.intro
  all_goals exact site txt (by decide) (fun _ => rfl)

#print axioms sites

end FormLang.Architecture.ServicePlatformSettleDispatchDecode
