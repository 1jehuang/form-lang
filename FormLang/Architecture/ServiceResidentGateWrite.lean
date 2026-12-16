import FormLang.Architecture.ServiceResidentGateStates

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

private theorem flagAccess {x : XSt} (a : Mapped x) (ok : InTable x) (al : Aligned x)
    (w : Bool) : Access x (flag x) w := by
  refine ⟨?_, ?_, ?_, a.ready _ ok.1 ok.2 w⟩ <;>
    unfold flag addr Sys.KReady.X64.base <;> unfold InTable at ok <;> unfold Aligned at al <;> omega

theorem ready {x : XSt} (t : Text x.m.mem) (h : Fits x) (a : Mapped x) (ok : InTable x)
    (al : Aligned x) : Trail 3 ⟨0x11e58e,chosen x⟩
      (branch (x.m.mem (flag x) = 1) 0x11e5a1 (compared x)) := by
  let y := (chosen x).set 2 (row x + 64)
  have idx := fire (x := chosen x) (at_11e58e t) (by decide) (by decide) trivial
  change Trail 1 _ ⟨0x11e592,(chosen x).set 2 ((row x + 64) % 2^64)⟩ at idx
  rw [(indexed ok.1 ok.2).2.2] at idx
  have loc : lookup y = flag x := by
    change (0x600200 + 8 * row x) % 2^64 = 0x600000 + 8 * (row x + 64)
    unfold InTable at ok
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have load := fire (x := y) (at_11e592 t) (by decide) (by decide) (by
    change Access y (lookup y) false
    rw [loc]
    exact flagAccess a ok al false)
  change Trail 1 _ ⟨0x11e59b,cmp (touch y (lookup y)) (x.m.mem (lookup y) % 2^64) 1⟩ at load
  rw [loc, Nat.mod_eq_of_lt (h.ready ok.1 ok.2 al)] at load
  have jump := fire (x := compared x) (at_11e59b t) (by decide) (by decide) trivial
  change Trail 1 _ ⟨if decide (x.m.mem (flag x) = 1) then 0x11e5a1 else 0x11e77c, compared x⟩ at jump
  simp only [decide_eq_true_eq] at jump
  exact (idx.join load).join jump

theorem clear {x : XSt} (t : Text x.m.mem) (a : Mapped x) (ok : InTable x) (al : Aligned x) :
    Trail 1 ⟨0x11e5a1,compared x⟩ ⟨0x11e5ad,taken x⟩ := by
  have loc : target (compared x) = flag x := by
    change (0x600000 + 8 * (row x + 64)) % 2^64 = 0x600000 + 8 * (row x + 64)
    unfold InTable at ok
    exact Nat.mod_eq_of_lt (by omega)
  have store := fire (x := compared x) (at_11e5a1 t) (by decide) (by decide) (by
    change Access (compared x) (target (compared x)) true
    rw [loc]
    exact flagAccess a ok al true)
  simp only [act, loc] at store
  exact store

#print axioms ready
#print axioms clear

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
