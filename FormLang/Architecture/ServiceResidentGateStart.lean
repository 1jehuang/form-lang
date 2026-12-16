import FormLang.Architecture.ServiceResidentGateStates

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

attribute [local irreducible] Trail fetch

private theorem choose (b : Bool) (p : Prop) [Decidable p] (h : b = true ↔ p) (i j : Nat) :
    (if b then i else j) = (if p then i else j) := by
  by_cases a : p
  · rw [ite_eq_left a, ite_eq_left (h.mpr a)]
  · rw [ite_eq_right a, ite_eq_right (mt h.mp a)]

theorem found {x : XSt} (t : Text x.m.mem) (h : Fits x) :
    Trail 2 (entry x) (branch (x.r 0 = 1) 0x11e55a (tested x)) := by
  have first := fire (x := x) (at_11e550 t) (by decide) (by decide) trivial
  change Trail 1 (entry x) ⟨0x11e554, cmp x (x.r 0 % 2^64) 1⟩ at first
  rw [Nat.mod_eq_of_lt h.rax] at first
  have last := fire (x := tested x) (at_11e554 t) (by decide) (by decide) trivial
  change Trail 1 _ ⟨if decide (x.r 0 = 1) then 0x11e55a else 0x11e77c, tested x⟩ at last
  rw [choose (decide (x.r 0 = 1)) (x.r 0 = 1) (by simp)] at last
  change Trail 1 (entry x) ⟨0x11e554, tested x⟩ at first
  change Trail 1 ⟨0x11e554, tested x⟩ (branch (x.r 0 = 1) 0x11e55a (tested x)) at last
  exact Trail.join first last

#print axioms found

private theorem le63 (n : Nat) : (n < 63 ∨ n = 63) ↔ n ≤ 63 := by omega

private theorem cursorStep {x : XSt} (t : Text x.m.mem) (h : Fits x) (a : Mapped x) :
    Trail 1 ⟨0x11e55a, tested x⟩ ⟨0x11e562, (touch (tested x) (addr CUR)).set 0 (row x)⟩ := by
  let v := touch (tested x) (addr CUR)
  have load := fire (x := tested x) (at_11e55a t) (by decide) (by decide) a.current
  change Trail 1 _ ⟨0x11e562, v.set 0 (row x % 2^64)⟩ at load
  rw [Nat.mod_eq_of_lt h.cursor] at load
  exact load

private theorem jumpStep {x : XSt} (t : Text x.m.mem) (h : Fits x) :
    Trail 1 ⟨0x11e56a, ranged x⟩ (branch (InTable x) 0x11e570 (ranged x)) := by
  let r := offset (row x)
  have last := fire (x := ranged x) (at_11e56a t) (by decide) (by decide) trivial
  change Trail 1 _ ⟨if decide (r < 63) || decide (r = 63) then 0x11e570 else 0x11e77c,
    ranged x⟩ at last
  have ok : (decide (r < 63) || decide (r = 63)) = true ↔ InTable x := by
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, le63 r]
    exact accepted h.cursor
  rw [choose _ _ ok] at last
  exact last

private theorem atSite {x : XSt} {m pc op k} (site : fetch m pc = some (op,k))
    (mem : m = x.m.mem) (lo : 0x11e550 ≤ pc) (hi : pc < 0x11e5ad) (ok : Permit x op) :
    Trail 1 ⟨pc,x⟩ (act op k ⟨pc,x⟩) := by
  subst m
  exact Gate.fire (x := x) site lo hi ok

private theorem middle (v : XSt) (n : Nat) (t : Text v.m.mem) :
    Trail 2 ⟨0x11e562, v.set 0 n⟩
      ⟨0x11e56a, cmp ((v.set 0 n).set 5 (offset n)) (offset n) 63⟩ := by
  have sub := atSite (x := v.set 0 n) (at_11e562 t) rfl (by decide) (by decide) trivial
  have test := atSite (x := (v.set 0 n).set 5 (offset n)) (at_11e566 t) rfl (by decide) (by decide) trivial
  have read (s : XSt) (i a : Nat) : (s.set i a).r i = a := by simp [XSt.set, XSt.r, X86.upd]
  simp only [act, read] at sub test
  unfold offset at *
  exact sub.join test

theorem range {x : XSt} (t : Text x.m.mem) (h : Fits x) (a : Mapped x) :
    Trail 4 ⟨0x11e55a,tested x⟩ (branch (InTable x) 0x11e570 (ranged x)) := by
  let v := touch (tested x) (addr CUR)
  exact ((cursorStep t h a).join (middle v (row x) t)).join (jumpStep t h)

#print axioms range

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
