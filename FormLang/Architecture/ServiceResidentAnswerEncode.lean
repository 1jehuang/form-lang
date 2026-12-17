import FormLang.Architecture.ServiceResidentAnswerRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

private theorem jumpInvalid {i : Nat} {x : XSt} (text : Text x.m.mem) :
    Trail i 1 ⟨0x11ea14,x⟩ ⟨0x11e80a,x⟩ := by
  have h := fire (i := i) (x := x) (at_11ea14 text) (by decide) trivial
  have pc : 0x11ea14 + 5 - 0x20f = (0x11e80a : Nat) := by decide
  rw [← pc]
  exact h

theorem invalid {i : Nat} {x : XSt} (text : Text x.m.mem) (z : x.r 8 = 0) :
    ∃ y : XSt, Trail i 2 ⟨0x11ea0f,x⟩ ⟨0x11e80a,y⟩ ∧ y.m.mem = x.m.mem ∧
      y.r 5 = x.r 5 ∧ encoded y .invalid := by
  let a := x.set 6 2
  have ta : Text a.m.mem := text
  refine ⟨a, ?_, rfl, rfl, rfl, z⟩
  have h := fire (i := i) (x := x) (at_11ea0f text) (by decide) trivial
  have j := jumpInvalid (i := i) (x := a) ta
  have pc : 0x11ea0f + 5 = (0x11ea14 : Nat) := by decide
  rw [← pc] at j
  exact h.join j

theorem result {i : Nat} {x : XSt} {v : UInt8} (text : Text x.m.mem) (dx : x.r 2 = v.toNat) :
    ∃ y : XSt, Trail i 3 ⟨0x11ea75,x⟩ ⟨0x11e80a,y⟩ ∧ y.m.mem = x.m.mem ∧
      y.r 5 = x.r 5 ∧ encoded y (.result v) := by
  let a := x.set 8 (x.r 2 % 2^32)
  refine ⟨a.set 6 3, ?_, rfl, rfl, rfl, ?_⟩
  · have h := fire (i := i) (x := x) (at_11ea75 text) (by decide) trivial
    have k := fire (i := i) (x := a) (at_11ea78 text) (by decide) trivial
    have j := fire (i := i) (x := a.set 6 3) (at_11ea7d text) (by decide) trivial
    have p : 0x11ea75 + 3 = (0x11ea78 : Nat) := by decide
    have q : 0x11ea78 + 5 = (0x11ea7d : Nat) := by decide
    have r : 0x11ea7d + 5 - 0x278 = (0x11e80a : Nat) := by decide
    change Trail i 1 ⟨0x11ea7d,a.set 6 3⟩ ⟨0x11ea7d + 5 - 0x278,a.set 6 3⟩ at j
    rw [r, ← q] at j
    have tail := k.join j
    rw [← p] at tail
    exact h.join tail
  · change x.r 2 % 2^32 = v.toNat
    rw [dx, Nat.mod_eq_of_lt (Nat.lt_trans v.toNat_lt (by decide))]

#print axioms invalid
#print axioms result

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
