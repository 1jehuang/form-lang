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

private theorem offset {i n : Nat} (hi : i < 16) (hn : n ≤ 271) :
    (271*i + (0x11c100+n)) % 2^64 = base i + n := by
  unfold base
  rw [Nat.mod_eq_of_lt (show 271*i + (0x11c100+n) < 2^64 by omega)]
  omega

private theorem skipPad {d : XSt} {i : Nat} (kept : Text d.m.mem) :
    Slice i 4 1 ⟨0x11e825,d⟩ ⟨0x11e830,d⟩ := by
  have h := fire (i := i) (x := d) (at_11e825 kept) (by decide) trivial
  exact single 4 h (idle rfl rfl rfl (by decide))

private theorem startCursor {c : XSt} {i : Nat} (kept : Text c.m.mem) (hi : i < 16)
    (scale : c.r 0 = 271*i) (dx : c.r 2 = base i + 271) :
    ∃ y : XSt, Slice i 3 2 ⟨0x11e81f,c⟩ ⟨0x11e830,y⟩ ∧ Cursor y i 0 := by
  let d := c.set 0 ((c.r 0 + 0x11c101) % 2^64)
  have h₄ := fire (i := i) (x := c) (at_11e81f kept) (by decide) trivial
  have ax : (c.r 0 + 0x11c101) % 2^64 = base i + 1 := by
    rw [scale]
    simpa only [Nat.reduceAdd] using offset hi (n := 1) (by decide)
  refine ⟨d, ?_, kept, ?_, dx⟩
  case refine_2 => simp only [d, set_r, ↓reduceIte, ax, Nat.mul_zero, Nat.add_zero]
  refine Slice.cons h₄ (idle rfl rfl rfl rfl) ?_
  exact skipPad (d := d) kept

private theorem finishSetup {b : XSt} {i : Nat} (kept : Text b.m.mem) (hi : i < 16)
    (scale : b.r 0 = 271*i) :
    ∃ y : XSt, Slice i 2 3 ⟨0x11e818,b⟩ ⟨0x11e830,y⟩ ∧ Cursor y i 0 := by
  let c := b.set 2 ((b.r 0 + 0x11c20f) % 2^64)
  have h₃ := fire (i := i) (x := b) (at_11e818 kept) (by decide) trivial
  have dx : (b.r 0 + 0x11c20f) % 2^64 = base i + 271 := by
    rw [scale]
    simpa only [Nat.reduceAdd] using offset hi (n := 271) (by decide)
  obtain ⟨y,tail,cursor⟩ := startCursor (c := c) kept hi scale (by simp only [c, set_r, ↓reduceIte, dx])
  exact ⟨y, Slice.cons h₃ (idle rfl rfl rfl rfl) tail, cursor⟩

theorem setup {x : XSt} {i : Nat} (text : Text x.m.mem) (hi : i < 16) (owner : x.r 5 = i) :
    ∃ y : XSt, Slice i 0 5 ⟨0x11e80a,x⟩ ⟨0x11e830,y⟩ ∧ Cursor y i 0 := by
  have low : base i < 0x11e000 := by unfold base; omega
  let a := x.set 0 (271*x.r 5 % 2^64)
  let p := (a.r 0 + 0x11c100) % 2^64
  let b := zeroAt a p
  have scale : a.r 0 = 271*i := by
    change 271*x.r 5 % 2^64 = _
    rw [owner, Nat.mod_eq_of_lt (show 271*i < 2^64 by omega)]
  have addr : p = base i := by
    unfold p
    rw [scale]
    simpa only [Nat.reduceAdd, Nat.mul_zero, Nat.add_zero] using offset hi (n := 0) (by decide)
  have kept : Text b.m.mem := Text.store (x := touch a p) (p := p) text
    (addr ▸ low)
  have h₁ := fire (i := i) (x := x) (at_11e80a text) (by decide) trivial
  have h₂ := fire (i := i) (x := a) (at_11e811 text) (by decide) addr
  obtain ⟨y,tail,cursor⟩ := finishSetup (b := b) kept hi scale
  refine ⟨y, ?_, cursor⟩
  refine Slice.cons h₁ (idle rfl rfl rfl rfl) ?_
  exact Slice.cons h₂ (erase p rfl rfl rfl addr rfl) tail

#print axioms setup

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
