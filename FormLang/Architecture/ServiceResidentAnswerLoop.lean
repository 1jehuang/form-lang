import FormLang.Architecture.ServiceResidentAnswerSlice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

private theorem branch (r : XSt) (j : Nat) (test : r.r 0 = r.r 2 ↔ j+1 = 135) :
    let y := Gate.cmp r (r.r 0) (r.r 2)
    act .again 2 ⟨0x11e83e,y⟩ = ⟨loopPC (j+1),y⟩ := by
  intro y
  change (⟨if decide (r.r 0 = r.r 2) = true then 0x11e840 else 0x11e830,y⟩ : S) = _
  simp only [decide_eq_true_eq, test, loopPC]

private theorem regs (x : XSt) (p k : Nat) : (zeroAt x p).r k = x.r k := rfl

private theorem finish {r : XSt} {i j : Nat} (c : Cursor r i (j+1)) :
    ∃ y : XSt, Slice i (5+5*j+3) 2 ⟨0x11e83b,r⟩ ⟨loopPC (j+1),y⟩ ∧ Cursor y i (j+1) := by
  let y := Gate.cmp r (r.r 0) (r.r 2)
  have h₄ : Trail i 1 ⟨0x11e83b,r⟩ ⟨0x11e83e,y⟩ := fire (at_11e83b c.text) (by decide) trivial
  have h₅ : Trail i 1 ⟨0x11e83e,y⟩ ⟨loopPC (j+1),y⟩ := by
    have test : r.r 0 = r.r 2 ↔ j+1 = 135 := by rw [c.ax, c.dx]; omega
    rw [← branch r j test]
    exact fire (x := y) (at_11e83e c.text) (by decide) trivial
  have t3 := count_loop (j := j) (r := 3) (by decide)
  have t4 := count_loop (j := j) (r := 4) (by decide)
  have t5 := count_loop (j := j) (r := 5) (by decide)
  refine ⟨y,.cons h₄ ?_ (.cons h₅ ?_ .nil), c.text,c.ax,c.dx⟩
  · exact idle (x := r) (y := y) rfl rfl rfl (t4.trans t3.symm)
  · exact idle (x := y) (y := y) rfl rfl rfl (t5.trans t4.symm)
private theorem keepZero {x : XSt} {p : Nat} (t : Text x.m.mem) (lo : p < 0x11e000) :
    Text (zeroAt x p).m.mem := Text.store (x := touch x p) t lo


/-- One live pair in the fixed 64-bit resident projection. -/
theorem iteration {x : XSt} {i j : Nat} (hi : i < 16) (lt : j < 135) (c : Cursor x i j) :
    ∃ y : XSt, Slice i (5+5*j) 5 ⟨0x11e830,x⟩ ⟨loopPC (j+1),y⟩ ∧ Cursor y i (j+1) := by
  let l := zeroAt x (x.r 0)
  let a := l.set 0 ((l.r 0+2) % 2^64)
  let p := (a.r 0+2^64-1) % 2^64
  let r := zeroAt a p
  have bound : base i + 271 < 0x11e000 := by unfold base; omega
  have ax := c.ax
  have next : a.r 0 = base i + 1 + 2*(j+1) := by
    change (x.r 0+2) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have addr : p = a.r 0 - 1 := by
    unfold p
    rw [show a.r 0+2^64-1 = a.r 0-1+2^64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have right : p = base i + (1+2*j+1) := by omega
  have left : x.r 0 = base i + (1+2*j) := by omega
  have lo : x.r 0 < 0x11e000 := by omega
  have lo' : p < 0x11e000 := by omega
  have ok : Permit i 0x11e833 x .left := by simp only [Permit]; omega
  have ok' : Permit i 0x11e83b a .right := by simp only [Permit]; omega
  have tl : Text l.m.mem := keepZero (x := x) c.text lo
  have ta : Text a.m.mem := tl
  have tr : Text r.m.mem := keepZero (x := a) ta lo'
  have h₁ : Trail i 1 ⟨0x11e830,x⟩ ⟨0x11e833,l⟩ := fire (x := x) (at_11e830 c.text) (by decide) ok
  have h₂ : Trail i 1 ⟨0x11e833,l⟩ ⟨0x11e837,a⟩ := fire (x := l) (at_11e833 tl) (by decide) trivial
  have h₃ : Trail i 1 ⟨0x11e837,a⟩ ⟨0x11e83b,r⟩ := fire (x := a) (at_11e837 ta) (by decide) ok'
  have cr : Cursor r i (j+1) := ⟨tr,(regs a p 0).trans next,
    (regs a p 2).trans ((regs x (x.r 0) 2).trans c.dx)⟩
  obtain ⟨y,tail,cy⟩ := finish cr
  have t0 := count_loop (j := j) (r := 0) (by decide)
  have t1 := count_loop (j := j) (r := 1) (by decide)
  have t2 := count_loop (j := j) (r := 2) (by decide)
  have t3 := count_loop (j := j) (r := 3) (by decide)
  refine ⟨y,.cons h₁ ?_ (.cons h₂ ?_ (.cons h₃ ?_ tail)),cy⟩
  · exact erase (x := x) (y := l) (x.r 0) rfl rfl rfl
      (left.trans (congrArg (base i + ·) t0.symm)) (t1.trans (congrArg Nat.succ t0.symm))
  · exact idle (x := l) (y := a) rfl rfl rfl (t2.trans t1.symm)
  · exact erase (x := a) (y := r) p rfl (regs a p 6) (regs a p 8)
      (right.trans (congrArg (base i + ·) t2.symm)) (t3.trans (congrArg Nat.succ t2.symm))

#print axioms iteration

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
