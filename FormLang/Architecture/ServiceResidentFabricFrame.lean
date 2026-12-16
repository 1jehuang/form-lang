import FormLang.Architecture.ServiceResidentFabricPhase

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

private theorem disjoint {p : Nat} (away : ¬Written p) :
    cell p < 0x11af00 ∨ 0x11b900 ≤ cell p := by
  unfold Written Scanned at away
  unfold cell
  omega

private theorem act_cell {s : S} {op : Op} (h : Permit s op) (st d : Status) (k p : Nat)
    (away : ¬Written p) :
    (act st d op k s).base.m.mem (cell p) = s.base.m.mem (cell p) := by
  have outside := disjoint away
  cases op with
  | storeDi | store8 | store11 =>
    simp only [Permit] at h
    apply ServiceResidentPacked.store_frame
    unfold cell at outside ⊢
    omega
  | saveBP | save13 | save14 | save3 | save12 | save15 =>
    simp only [Permit] at h
    simp only [act, save, XSt.setM, X86.upd, h]
    apply ite_eq_right
    omega
  | je | jne | jae | input => simp only [act]; split <;> rfl
  | _ => rfl

/-- A permitted header instruction preserves every byte outside the linked write set. -/
theorem Fixed.next {x s st d u} (f : Fixed x s) (a : Access s)
    (r : step st d s = some u) : Fixed x u := by
  unfold step at r
  split at r
  · contradiction
  cases e : fetch s.base.m.mem s.pc with
  | none => rw [e] at r; contradiction
  | some pair =>
    obtain ⟨op,k⟩ := pair
    rw [e] at r
    change (if port s op then some (act st d op k s) else none) = some u at r
    split at r
    · cases r
      intro p away
      refine Eq.trans ?_ (f p away)
      unfold Prime.image
      rw [show p - p % 8 = cell p from rfl, act_cell (a.data e) st d k p away]
    · contradiction

#print axioms Fixed.next

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
