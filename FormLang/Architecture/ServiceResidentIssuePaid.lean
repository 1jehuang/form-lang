import FormLang.Architecture.ServiceResidentIssuePolicy

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

/-- Successful payment, with the live cut between the two bank stores. -/
theorem pay {x : XSt} {i : Nat} (t : Code x.m.mem) (hi : i < 16) (dx : x.r 2 = 16*i)
    (ax : x.r 0 < 2^64-1) (fit : x.r 6 < 2^64) (ok : x.r 11 ≤ x.r 6) :
    ∃ y z : XSt, Trail i 3 ⟨0x11e6b6,x⟩ ⟨0x11e6c4,y⟩ ∧
      Trail i 1 ⟨0x11e6c4,y⟩ ⟨0x11e6cb,z⟩ ∧
      y.m.mem = X86.upd x.m.mem (0x11b800+16*i) (x.r 0+1) ∧
      z.m.mem = X86.upd y.m.mem (0x11b808+16*i) (x.r 6-x.r 11) ∧
      z.r 0 = x.r 0+1 ∧ z.r 6 = x.r 6-x.r 11 ∧ z.r 8 = x.r 8 ∧
      z.r 1 = x.r 1 ∧ z.r 9 = x.r 9 := by
  have epoch : (x.r 0+1) % 2^64 = x.r 0+1 := Nat.mod_eq_of_lt (by omega)
  have fuel : (x.r 6-x.r 11) % 2^64 = x.r 6-x.r 11 := Nat.mod_eq_of_lt (by omega)
  let a := x.set 0 (x.r 0+1)
  let b := a.set 6 (x.r 6-x.r 11)
  have inc := fire (i := i) (x := x) (at_11e6b6 (text t)) (by decide) trivial
  change Trail i 1 _ ⟨0x11e6ba,x.set 0 ((x.r 0+1) % 2^64)⟩ at inc
  rw [epoch] at inc
  have sub := fire (i := i) (x := a) (at_11e6ba (text t)) (by decide) trivial
  change Trail i 1 _ ⟨0x11e6bd,a.set 6 ((x.r 6+2^64-x.r 11) % 2^64)⟩ at sub
  rw [show x.r 6+2^64-x.r 11 = x.r 6-x.r 11+2^64 by omega, Nat.add_mod_right, fuel] at sub
  have ep := (address (x := b) hi dx).1
  have first := fire (i := i) (x := b) (at_11e6bd (text t)) (by decide) ep
  change Trail i 1 _ ⟨0x11e6c4,put b (epochPtr b) (x.r 0+1)⟩ at first
  rw [ep] at first
  let y := put b (0x11b800+16*i) (x.r 0+1)
  have mem : y.m.mem = X86.upd x.m.mem (0x11b800+16*i) (x.r 0+1) := by
    unfold y put
    rw [epoch]
    rfl
  have live : Code y.m.mem := t.keep (by
    intro p lo _
    rw [mem, X86.upd, ite_eq_right (by omega)])
  have fp := (address (x := y) hi dx).2
  have last := fire (i := i) (x := y) (at_11e6c4 (text live)) (by decide) fp
  change Trail i 1 _ ⟨0x11e6cb,put y (fuelPtr y) (x.r 6-x.r 11)⟩ at last
  rw [fp] at last
  refine ⟨y,_,(inc.join sub).join first,last,mem,?_,rfl,rfl,rfl,rfl,rfl⟩
  unfold put
  rw [fuel]
  rfl

#print axioms pay

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
