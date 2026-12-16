import FormLang.Architecture.ServiceResidentIssuePolicy

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

theorem cancel {x : XSt} {i : Nat} (t : Code x.m.mem) (hi : i < 16)
    (dx : x.r 2 = 16*i) (ax : x.r 0 < 2^64-1) :
    ∃ y : XSt, Trail i 4 ⟨0x11eb51,x⟩ ⟨0x11e80a,y⟩ ∧
      y.m.mem = X86.upd x.m.mem (0x11b800+16*i) (x.r 0+1) ∧ y.r 6 = x.r 6 ∧ y.r 8 = 0 := by
  let a := x.set 0 ((x.r 0+1) % 2^64)
  let b := a.set 8 0
  let y := put b (epochPtr b) (b.r 0)
  have addr : epochPtr b = 0x11b800+16*i := (address (x := b) hi dx).1
  have mem : y.m.mem = X86.upd x.m.mem (0x11b800+16*i) (x.r 0+1) := by
    change X86.upd x.m.mem (epochPtr b) (((x.r 0+1) % 2^64) % 2^64) = _
    rw [addr,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  have live : Code y.m.mem := by
    apply t.keep
    intro p lo _
    rw [mem]
    exact ite_eq_right (by omega : p ≠ 0x11b800+16*i)
  have h₁ := Issue.fire (i := i) (x := x) (at_11eb51 (text t)) (by decide) trivial
  have h₂ := Issue.fire (i := i) (x := a) (at_11eb55 (text t)) (by decide) trivial
  have h₃ := Issue.fire (i := i) (x := b) (at_11eb58 (text t)) (by decide) addr
  have h₄ := Issue.fire (i := i) (x := y) (at_11eb5f (text live)) (by decide) trivial
  change Trail i 1 ⟨0x11eb51,x⟩ ⟨0x11eb55,a⟩ at h₁
  change Trail i 1 ⟨0x11eb55,a⟩ ⟨0x11eb58,b⟩ at h₂
  change Trail i 1 ⟨0x11eb58,b⟩ ⟨0x11eb5f,y⟩ at h₃
  change Trail i 1 ⟨0x11eb5f,y⟩ ⟨0x11eb5f+5-858,y⟩ at h₄
  rw [show 0x11eb5f+5-858 = 0x11e80a by decide] at h₄
  exact ⟨y,h₁.join (h₂.join (h₃.join h₄)),mem,rfl,rfl⟩

theorem fail {x : XSt} (t : Text x.m.mem) (i : Nat) :
    ∃ y : XSt, Trail i 2 ⟨0x11e805,x⟩ ⟨0x11e80a,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r 6 = 0 ∧ y.r 8 = 0 := by
  let a := x.set 6 0
  have h₁ := Issue.fire (i := i) (x := x) (at_11e805 t) (by decide) trivial
  have h₂ := Issue.fire (i := i) (x := a) (at_11e807 t) (by decide) trivial
  exact ⟨a.set 8 0,h₁.join h₂,rfl,rfl,rfl⟩

#print axioms cancel
#print axioms fail

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
