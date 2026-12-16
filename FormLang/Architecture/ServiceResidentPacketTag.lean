import FormLang.Architecture.ServiceResidentPacketBranch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

private theorem readTag {b x : XSt} {a i : Nat} (mem : b.m.mem = x.m.mem)
    (addr : a = start i) : (readByte b 6 a).r 6 = tag x i := by
  subst a
  exact byte_eq (x := b) (y := x) mem (start i)

private theorem preserved (b : XSt) (a : Nat) :
    let c := readByte b 6 a
    c.r 1 = b.r 1 ∧ c.r 2 = b.r 2 ∧ c.m.mem = b.m.mem := ⟨rfl,rfl,rfl⟩

private theorem finishTag {x c : XSt} {i : Nat} (tc : Text c.m.mem)
    (hc : c.r 6 = tag x i) :
    ∃ y : XSt, Trail i 2 ⟨0x11e5cb,c⟩ (branch (tag x i = 1) 0x11e5d5 y) ∧
      y.r 1 = c.r 1 ∧ y.r 2 = c.r 2 ∧ y.r 6 = tag x i := by
  let y := Gate.cmp c (c.r 6 % 256) 1
  have flag : (y.zf = true) = (tag x i = 1) := by
    change (decide (c.r 6 % 256 = 1) = true) = _
    rw [decide_eq_true_eq,hc,Nat.mod_eq_of_lt (show tag x i < 256 from octet_lt x (start i))]
  refine ⟨y,?_,rfl,rfl,hc⟩
  have h₄ := Packet.fire (i := i) (x := c) (at_11e5cb tc) (by decide) (by decide) trivial
  have h₅ := Packet.fire (i := i) (x := y) (at_11e5cf tc) (by decide) (by decide) trivial
  change Trail i 1 ⟨0x11e5cf,y⟩ (branch (y.zf = true) 0x11e5d5 y) at h₅
  simp only [branch,flag] at h₅
  exact h₄.join h₅

theorem tagged {x : XSt} {i} (t : Text x.m.mem) (hi : i < 16) (idx : x.r 5 = i) :
    ∃ y : XSt, Trail i 5 ⟨0x11e5bb,x⟩ (branch (tag x i = 1) 0x11e5d5 y) ∧
      y.r 1 = 271*i ∧ y.r 2 = i ∧ y.r 6 = tag x i := by
  let a := x.set 2 (x.r 5 % 2^32)
  have ha : a.r 2 = i := by
    change x.r 5 % 2^32 = i
    rw [idx,Nat.mod_eq_of_lt (by omega)]
  let b := a.set 1 (271*a.r 2 % 2^64)
  have hb : b.r 1 = 271*i := by
    change 271*a.r 2 % 2^64 = 271*i
    rw [ha,Nat.mod_eq_of_lt (by omega)]
  have addr : atReg b 1 0x11c100 = start i := reg hb hi (by decide)
  let c := readByte b 6 (atReg b 1 0x11c100)
  have hc : c.r 6 = tag x i := readTag (b := b) (x := x) rfl addr
  have keep := preserved b (atReg b 1 0x11c100)
  have tc : Text c.m.mem := keep.2.2.symm ▸ (show Text b.m.mem from t)
  obtain ⟨y,endTrail,r1,r2,r6⟩ := finishTag tc hc
  refine ⟨y,?_,r1.trans (keep.1.trans hb),r2.trans (keep.2.1.trans ha),r6⟩
  have h₁ := Packet.fire (i := i) (x := x) (at_11e5bb t) (by decide) (by decide) trivial
  have h₂ := Packet.fire (i := i) (x := a) (at_11e5bd t) (by decide) (by decide) trivial
  have h₃ := Packet.fire (i := i) (x := b) (at_11e5c4 t) (by decide) (by decide) addr
  exact h₁.join (h₂.join (h₃.join endTrail))

#print axioms tagged

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
