import FormLang.Architecture.ServiceResidentPacketBranch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

private theorem cap_ok {n : Nat} (h : n < 65536) :
    (decide (delta n < 256) || decide (delta n = 256)) = true ↔ sized n := by
  rw [← fits h, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

private theorem read_text (x : XSt) (r a : Nat) (t : Text x.m.mem) :
    Text (readByte x r a).m.mem := t

private theorem set_text (x : XSt) (r v : Nat) (t : Text x.m.mem) :
    Text (x.set r v).m.mem := t

private theorem cmp_r (x : XSt) (q : Nat) : (Gate.cmp x (x.r 0) 256).r q = x.r q := rfl

private theorem jump {g : XSt} {n i : Nat} (tg : Text g.m.mem)
    (ok : (g.cf || g.zf) = true ↔ sized n) :
    Trail i 1 ⟨0x11e5f4,g⟩ (branch (sized n) 0x11e5fa g) := by
  have h8 := Packet.fire (i := i) (x := g) (at_11e5f4 tg) (by decide) (by decide) trivial
  change Trail i 1 ⟨0x11e5f4,g⟩ (branch ((g.cf || g.zf) = true) 0x11e5fa g) at h8
  simp only [branch,ok] at h8
  exact h8

private theorem flags {v n : Nat} (h : v = delta n) (bound : n < 65536) :
    (decide (v < 256) || decide (v = 256)) = true ↔ sized n := by
  subst v
  exact cap_ok bound

private theorem compareCap {f : XSt} {i n : Nat} (tf : Text f.m.mem)
    (bound : n < 65536) (fh : f.r 0 = delta n) :
    ∃ g : XSt, Trail i 2 ⟨0x11e5ee,f⟩ (branch (sized n) 0x11e5fa g) ∧
      g.r 0 = delta n ∧ g.r 2 = f.r 2 ∧ g.r 6 = f.r 6 := by
  let g := Gate.cmp f (f.r 0) 256
  have h7 := Packet.fire (i := i) (x := f) (at_11e5ee tf) (by decide) (by decide) trivial
  have ok : (g.cf || g.zf) = true ↔ sized n := flags fh bound
  have last := jump (g := g) (i := i) tf ok
  exact ⟨g,h7.join last,(cmp_r f 0).trans fh,rfl,rfl⟩

private theorem set0 (x : XSt) (v : Nat) : (x.set 0 v).r 0 = v := rfl

private theorem finish {e : XSt} {i n : Nat} (te : Text e.m.mem)
    (bound : n < 65536) (eh : e.r 0 = n) :
    ∃ g : XSt, Trail i 3 ⟨0x11e5ea,e⟩ (branch (sized n) 0x11e5fa g) ∧
      g.r 0 = delta n ∧ g.r 2 = e.r 2 ∧ g.r 6 = e.r 6 := by
  let f := e.set 0 (delta (e.r 0))
  have fh : f.r 0 = delta n := (set0 e (delta (e.r 0))).trans (congrArg delta eh)
  have h6 := Packet.fire (i := i) (x := e) (at_11e5ea te) (by decide) (by decide) trivial
  obtain ⟨g,path,r0,r2,r6⟩ := compareCap (f := f) (i := i) te bound fh
  exact ⟨g,h6.join path,r0,r2,r6⟩

private theorem combine {b x : XSt} {i : Nat} (tb : Text b.m.mem)
    (bh : b.r 0 = byte x (0x11c102 + 271*i)) (bl : b.r 1 = byte x (0x11c101 + 271*i)) :
    ∃ y : XSt, Trail i 6 ⟨0x11e5e3,b⟩ (branch (sized (count x i)) 0x11e5fa y) ∧
      y.r 0 = delta (count x i) ∧ y.r 2 = b.r 2 ∧ y.r 6 = b.r 6 := by
  let c := b.set 0 (256*b.r 0 % 2^32)
  let d := c.set 0 ((c.r 0 + c.r 1) % 2^32)
  let e := d.set 0 (d.r 0 % 2^32)
  have bound := count_lt x i
  have small : count x i % 2^32 = count x i := Nat.mod_eq_of_lt (by omega)
  have ch : c.r 0 = 256 * byte x (0x11c102 + 271*i) := by
    rw [show c.r 0 = _ from set0 b (256*b.r 0 % 2^32)]
    rw [bh,Nat.mod_eq_of_lt (by have := octet_lt x (0x11c102 + 271*i); omega)]
  have dh : d.r 0 = count x i := by
    rw [show d.r 0 = _ from set0 c ((c.r 0 + c.r 1) % 2^32),show c.r 1 = b.r 1 from rfl]
    rw [ch,bl,Nat.add_comm]
    exact small
  have eh : e.r 0 = count x i := by
    rw [show e.r 0 = _ from set0 d (d.r 0 % 2^32)]
    rw [dh,small]
  have tc : Text c.m.mem := set_text b 0 (256*b.r 0 % 2^32) tb
  have td : Text d.m.mem := set_text c 0 ((c.r 0 + c.r 1) % 2^32) tc
  have te : Text e.m.mem := set_text d 0 (d.r 0 % 2^32) td
  have h3 := Packet.fire (i := i) (x := b) (at_11e5e3 tb) (by decide) (by decide) trivial
  have h4 := Packet.fire (i := i) (x := c) (at_11e5e6 tc) (by decide) (by decide) trivial
  have h5 := Packet.fire (i := i) (x := d) (at_11e5e8 td) (by decide) (by decide) trivial
  obtain ⟨y,path,r0,r2,r6⟩ := finish (i := i) te bound eh
  exact ⟨y,((h3.join h4).join h5).join path,r0,r2,r6⟩

private theorem reads (x : XSt) (u v : Nat) :
    let b := readByte (readByte x 0 u) 1 v
    b.r 0 = byte x u ∧ b.r 1 = byte x v ∧ b.r 2 = x.r 2 ∧ b.r 6 = x.r 6 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem outer_count {x : XSt} {i} (t : Text x.m.mem) (hi : i < 16) (base : x.r 1 = 271*i) :
    ∃ y : XSt, Trail i 8 ⟨0x11e5d5,x⟩ (branch (sized (count x i)) 0x11e5fa y) ∧
      y.r 0 = delta (count x i) ∧ y.r 2 = x.r 2 ∧ y.r 6 = x.r 6 := by
  let a := readByte x 0 (atReg x 1 0x11c102)
  let b := readByte a 1 (atReg a 1 0x11c101)
  have ah := reg (off := 0x11c102) base hi (by decide)
  have al := reg (off := 0x11c101) (x := a) (r := 1) base hi (by decide)
  have ph : atReg x 1 0x11c102 = start i + 2 := by rw [ah,Admission.start]; omega
  have pl : atReg a 1 0x11c101 = start i + 1 := by rw [al,Admission.start]; omega
  obtain ⟨rhi,rlo,keep2,keep6⟩ := reads x (atReg x 1 0x11c102) (atReg a 1 0x11c101)
  have bh : b.r 0 = byte x (0x11c102 + 271*i) := rhi.trans (congrArg (byte x) ah)
  have bl : b.r 1 = byte x (0x11c101 + 271*i) := rlo.trans (congrArg (byte x) al)
  have h1 := Packet.fire (i := i) (x := x) (at_11e5d5 t) (by decide) (by decide) ph
  have ta : Text a.m.mem := read_text x 0 (atReg x 1 0x11c102) t
  have tb : Text b.m.mem := read_text a 1 (atReg a 1 0x11c101) ta
  have h2 := Packet.fire (i := i) (x := a) (at_11e5dc ta) (by decide) (by decide) pl
  obtain ⟨y,path,r0,r2,r6⟩ := combine (x := x) (i := i) tb bh bl
  exact ⟨y,(h1.join h2).join path,r0,r2.trans keep2,r6.trans keep6⟩

#print axioms outer_count

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
