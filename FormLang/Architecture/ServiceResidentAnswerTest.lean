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

private theorem badDXStep (p : Nat) (x : XSt) (h : p+6 = 0x11e77c+0x293) :
    act .badDX 6 ⟨p,x⟩ = ⟨if x.zf then p+6 else 0x11e77c,x⟩ := by
  have e : p+6-0x293 = 0x11e77c := Nat.sub_eq_of_eq_add h
  exact congrArg (fun q => S.mk (if x.zf then p+6 else q) x) e

private theorem badAXStep (p : Nat) (x : XSt) (h : p+6 = 0x11e77c+0x2ec) :
    act .badAX 6 ⟨p,x⟩ = ⟨if x.zf then p+6 else 0x11e77c,x⟩ := by
  have e : p+6-0x2ec = 0x11e77c := Nat.sub_eq_of_eq_add h
  exact congrArg (fun q => S.mk (if x.zf then p+6 else q) x) e

private theorem largeStep (p : Nat) (x : XSt) (h : p+6 = 0x11e77c+0x2f9) :
    act .large 6 ⟨p,x⟩ = ⟨if x.cf || x.zf then p+6 else 0x11e77c,x⟩ := by
  have e : p+6-0x2f9 = 0x11e77c := Nat.sub_eq_of_eq_add h
  exact congrArg (fun q => S.mk (if x.cf || x.zf then p+6 else q) x) e

theorem tests {i : Nat} {x : XSt} (text : Text x.m.mem) :
    ∃ y : XSt, Trail i 4 ⟨0x11ea01,x⟩
      ⟨(if x.r 0 = 0 then if x.r 2 = 0 then 0x11ea0f else 0x11e77c
        else if x.r 0 = 1 then 0x11ea68 else 0x11e77c),y⟩ ∧
      y.m.mem = x.m.mem ∧ ∀ q, q ≠ 0 → y.r q = x.r q := by
  let a := Gate.cmp x (x.r 0) 0
  have first := (fire (i := i) (x := x) (at_11ea01 text) (by decide) trivial).join
    (fire (pc := 0x11ea04) (x := a) (at_11ea04 text) (by decide) trivial)
  change Trail i 2 _ ⟨(if decide (x.r 0 = 0) then 0x11ea06 else 0x11ea5e),a⟩ at first
  simp only [decide_eq_true_eq] at first
  by_cases h : x.r 0 = 0
  · rw [ite_eq_left h] at first ⊢
    let d := Gate.cmp a (x.r 2) 0
    have jump := fire (i := i) (x := d) (at_11ea09 text) (by decide) trivial
    rw [badDXStep 0x11ea09 d rfl] at jump
    have last := (fire (i := i) (x := a) (at_11ea06 text) (by decide) trivial).join jump
    change Trail i 2 _ ⟨(if decide (x.r 2 = 0) then 0x11ea0f else 0x11e77c),d⟩ at last
    simp only [decide_eq_true_eq] at last
    exact ⟨d,first.join last,rfl,fun _ _ => rfl⟩
  · rw [ite_eq_right h] at first ⊢
    let b := Gate.cmp (a.set 0 ((x.r 0+2^64-1) % 2^64)) (x.r 0) 1
    have jump := fire (i := i) (x := b) (at_11ea62 text) (by decide) trivial
    rw [badAXStep 0x11ea62 b rfl] at jump
    have last := (fire (i := i) (x := a) (at_11ea5e text) (by decide) trivial).join jump
    change Trail i 2 _ ⟨(if decide (x.r 0 = 1) then 0x11ea68 else 0x11e77c),b⟩ at last
    simp only [decide_eq_true_eq] at last
    refine ⟨b,first.join last,rfl,?_⟩
    intro q ne
    change (if q = 0 then (x.r 0+2^64-1) % 2^64 else x.r q) = x.r q
    exact ite_eq_right ne

theorem threshold {i : Nat} {x : XSt} (text : Text x.m.mem) :
    ∃ y : XSt, Trail i 2 ⟨0x11ea68,x⟩
      ⟨(if x.r 2 < 256 then 0x11ea75 else 0x11e77c),y⟩ ∧
      y.m.mem = x.m.mem ∧ ∀ q, y.r q = x.r q := by
  let y := Gate.cmp x (x.r 2) 255
  have jump := fire (i := i) (x := y) (at_11ea6f text) (by decide) trivial
  rw [largeStep 0x11ea6f y rfl] at jump
  have pair := (fire (i := i) (x := x) (at_11ea68 text) (by decide) trivial).join jump
  change Trail i 2 _ ⟨(if decide (x.r 2 < 255) || decide (x.r 2 = 255)
    then 0x11ea75 else 0x11e77c),y⟩ at pair
  simp only [Bool.or_eq_true, decide_eq_true_eq,
    show (x.r 2 < 255 ∨ x.r 2 = 255) ↔ x.r 2 < 256 by omega] at pair
  exact ⟨y,pair,rfl,fun _ => rfl⟩

#print axioms tests
#print axioms threshold

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
