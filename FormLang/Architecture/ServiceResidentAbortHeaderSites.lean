import FormLang.Architecture.ServiceResidentTrafficSites

/-! Startup offsets relative to 0x11e000 under the TrafficLoops projection.
An index names a scheduled byte, not evidence of reaching that instruction. -/
namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf ServiceResidentWitnessElf.Traffic

/-- FORM16, nonce, enabled mask, eight epoch then eight fuel bytes per
selected entry, READY and nonce echo. -/
def headerInit (n count : Nat) : Nat :=
  if n < 7 then 0x1e2 else if n < 15 then 0x222 else if n < 17 then 0x271
  else if n < 17+16*count then (if (n-17)%16 < 8 then 0x2d8 else 0x363)
  else if n < 22+16*count then 0x321 else 0x3b3

/-- Early XOR EAX; RET. Allocate 0x88 and form the mask pointer before
mask input. XOR ECX; ADD RSP; MOV EAX,ECX; RET unwinds that frame.
After mask input save RBP at +0x60. Fuel timeout branches to the common
restore, but line error falls through to its duplicate, not to 0x2f3. -/
def headerReturns (u : Reader) : Bool :=
  u 0x203 3 == 0xc3c031 &&
  u 0x265 7 == 0x88ec8148 && u 0x26c 5 == 0x3c247c8d48 &&
  u 0x293 2 == 0xc931 && u 0x295 7 == 0x88c48148 && u 0x29c 3 == 0xc3c889 &&
  u 0x2b6 5 == 0x3c2474b70f && u 0x2bb 5 == 0x60246c8948 &&
  u 0x2cc 1 == 0x74 && rel8 u 0x2cc == 0x2f3 &&
  u 0x2f3 6 == 0xeb60246c8b48 && rel8 u 0x2f8 == 0x293 &&
  u 0x377 2 == 0x840f && rel32 u 0x378 == 0x2f3 &&
  u 0x385 1 == 0x74 && rel8 u 0x385 == 0x370 &&
  u 0x387 6 == 0xe960246c8b48 && rel32 u 0x38c == 0x293

structure HeaderSite (n count : Nat) : Prop where
  index : n < 30+16*count
  linked : Linked resident
  bytes : headerReturns (read resident) = true
  site : ∃ p ∈ headerSites, verified (read resident) p = true ∧
    p.init = headerInit n count ∧ p.tx = decide (n < 7 ∨ 17+16*count ≤ n) ∧
    p.fail = (if n < 15 then 0x203 else if n < 17 then 0x293 else 0x2f3)

private theorem returns_checked : headerReturns (read resident) = true := by
  unfold Traffic.read
  simp only [residentView.le]
  decide +kernel

private def matchesHeader (i : Nat) (tx : Bool) (f : Nat) :=
  headerSites.any fun p => p.init == i && p.tx == tx && p.fail == f

theorem header_site (n count : Nat) (lt : n < 30+16*count) : HeaderSite n count := by
  have found : matchesHeader (headerInit n count) (decide (n < 7 ∨ 17+16*count ≤ n))
      (if n < 15 then 0x203 else if n < 17 then 0x293 else 0x2f3) := by
    unfold headerInit
    repeat' first | split | omega | (rw [decide_eq_true (by omega)] ; decide +kernel) |
      (rw [decide_eq_false (by omega)] ; decide +kernel)
  obtain ⟨p,mem,h⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨lt, linked, returns_checked, p, mem, List.all_eq_true.mp header_sites p mem,
    h.1.1, h.1.2, h.2⟩

end FormLang.Architecture.ServiceResident.Abort
