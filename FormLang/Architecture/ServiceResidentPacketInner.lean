import FormLang.Architecture.ServiceResidentPacketBranch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

private theorem packed (x : XSt) (i : Nat) :
    (256*byte x (0x11c10e+271*i) % 2^32 + byte x (0x11c10d+271*i)) % 2^32 = size x i := by
  have bound := octet_lt x (0x11c10e+271*i)
  rw [Nat.mod_eq_of_lt (show 256 * byte x (0x11c10e+271*i) < 2^32 by omega), Nat.add_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (size_lt x i) (by decide : 65536 < 2^32))

private theorem finish {g : XSt} {i a b : Nat} (t : Text g.m.mem)
    (ha : g.r 0 = a) (hb : g.r 11 = b) :
    let y := Gate.cmp g (g.r 0) (g.r 11)
    Trail i 1 ⟨0x11e625,y⟩ (branch (b = a) 0x11e62b y) := by
  intro y
  have s8 := Packet.fire (i := i) (x := y) (at_11e625 t) (by decide) (by decide) trivial
  have pc : (if decide (g.r 0 = g.r 11) then 0x11e62b else 0x11e805) =
      (if b = a then 0x11e62b else 0x11e805) := by
    rw [ha,hb]
    by_cases h : a = b
    · simp [h]
    · simp [h,Ne.symm h]
  change Trail i 1 ⟨0x11e625,y⟩ ⟨if decide (g.r 0 = g.r 11) then 0x11e62b else 0x11e805,y⟩ at s8
  rw [pc] at s8
  exact s8


private theorem chain {i n : Nat} {a b c d e f : S}
    (p : Trail i 1 a b) (q : Trail i 1 b c) (r : Trail i 1 c d) (s : Trail i 1 d e)
    (t : Trail i n e f) : Trail i (n+4) a f := by
  rw [Nat.add_comm]
  exact (((p.join q).join r).join s).join t

private theorem assemble {x d : XSt} {i : Nat} (t : Text d.m.mem)
    (len : d.r 0 = count x i - 12) (h7 : d.r 7 = byte x (0x11c10e+271*i))
    (h8 : d.r 8 = byte x (0x11c10d+271*i)) :
    ∃ y : XSt, Trail i 5 ⟨0x11e618,d⟩ (branch (size x i = count x i - 12) 0x11e62b y) ∧
      y.r 1 = d.r 1 ∧ y.r 10 = size x i ∧ y.r 11 = size x i ∧
      y.r 2 = d.r 2 ∧ y.r 6 = d.r 6 := by
  let e := d.set 7 (256*d.r 7 % 2^32)
  let f := e.set 11 ((e.r 7 + e.r 8) % 2^32)
  let g := f.set 10 (f.r 11)
  let y := Gate.cmp g (g.r 0) (g.r 11)
  have total : g.r 11 = size x i := by
    change (256*d.r 7 % 2^32 + d.r 8) % 2^32 = _
    rw [h7,h8]
    exact packed x i
  refine ⟨y,?_,rfl,total,total,rfl,rfl⟩
  have s4 : Trail i 1 ⟨0x11e618,d⟩ ⟨0x11e61b,e⟩ :=
    Packet.fire (i := i) (x := d) (at_11e618 t) (by decide) (by decide) trivial
  have s5 : Trail i 1 ⟨0x11e61b,e⟩ ⟨0x11e61f,f⟩ :=
    Packet.fire (i := i) (x := e) (at_11e61b t) (by decide) (by decide) trivial
  have s6 : Trail i 1 ⟨0x11e61f,f⟩ ⟨0x11e622,g⟩ :=
    Packet.fire (i := i) (x := f) (at_11e61f t) (by decide) (by decide) trivial
  have s7 : Trail i 1 ⟨0x11e622,g⟩ ⟨0x11e625,y⟩ :=
    Packet.fire (i := i) (x := g) (at_11e622 t) (by decide) (by decide) trivial
  have last := finish (g := g) (i := i) (a := count x i - 12) t len total
  have q := chain s4 s5 s6 s7 last
  exact q


private theorem reads (a : XSt) (u p v : Nat) (t : Text a.m.mem) :
    let b := readByte a 7 u
    let c := b.set 1 p
    let d := readByte c 8 v
    Text b.m.mem ∧ Text c.m.mem ∧ Text d.m.mem ∧ d.r 7 = byte a u ∧ d.r 8 = byte a v ∧
    d.r 0 = a.r 0 ∧ d.r 1 = p ∧ d.r 2 = a.r 2 ∧ d.r 6 = a.r 6 :=
  ⟨t,t,t,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem strideKeep (a : XSt) (u p : Nat) :
    let b := readByte a 7 u
    b.r 8 = a.r 8 ∧ (b.set 1 p).r 8 = a.r 8 := ⟨rfl,rfl⟩

theorem embedded {x : XSt} {i} (t : Text x.m.mem) (hi : i < 16) (idx : x.r 5 = i)
    (len : x.r 0 = count x i - 12) :
    ∃ y : XSt, Trail i 9 ⟨0x11e5fa,x⟩ (branch (size x i = count x i - 12) 0x11e62b y) ∧
      y.r 1 = data i ∧ y.r 10 = size x i ∧ y.r 11 = size x i ∧
      y.r 2 = x.r 2 ∧ y.r 6 = x.r 6 := by
  let a := x.set 8 (271*x.r 5 % 2^64)
  let b := readByte a 7 (atReg a 8 0x11c10e)
  have stride : a.r 8 = 271*i := by
    change 271*x.r 5 % 2^64 = _
    rw [idx,Nat.mod_eq_of_lt (by omega)]
  have high := reg (off := 0x11c10e) stride hi (by decide)
  let c := b.set 1 (atReg b 8 0x11c103)
  let d := readByte c 8 (atReg c 8 0x11c10d)
  have sk := strideKeep a (atReg a 8 0x11c10e) (atReg b 8 0x11c103)
  have low := reg (x := c) (r := 8) (off := 0x11c10d) (sk.2.trans stride) hi (by decide)
  have ptr := reg (x := b) (r := 8) (off := 0x11c103) (sk.1.trans stride) hi (by decide)
  obtain ⟨tb,tc,td,r7,r8,r0,r1,r2,r6⟩ := reads a (atReg a 8 0x11c10e) (atReg b 8 0x11c103)
    (atReg c 8 0x11c10d) t
  have h7 : d.r 7 = byte x (0x11c10e+271*i) := r7.trans ((congrArg (byte a) high).trans (byte_eq (x := a) (y := x) rfl _))
  have h8 : d.r 8 = byte x (0x11c10d+271*i) := r8.trans ((congrArg (byte a) low).trans (byte_eq (x := a) (y := x) rfl _))
  have ph : atReg a 8 0x11c10e = start i + 14 := by rw [high]; unfold Admission.start; omega
  have s0 :=
    Packet.fire (i := i) (x := x) (at_11e5fa t) (by decide) (by decide) trivial
  have s1 :=
    Packet.fire (i := i) (x := a) (at_11e601 t) (by decide) (by decide) ph
  have pl : atReg c 8 0x11c10d = start i + 13 := by rw [low]; unfold Admission.start; omega
  have s2 :=
    Packet.fire (i := i) (x := b) (at_11e609 tb) (by decide) (by decide) trivial
  have s3 :=
    Packet.fire (i := i) (x := c) (at_11e610 tc) (by decide) (by decide) pl
  obtain ⟨y,tail,h1,h10,h11,h2,h6⟩ := assemble (x := x) (d := d) (i := i) td (r0.trans len) h7 h8
  exact ⟨y,chain s0 s1 s2 s3 tail,h1.trans (r1.trans ptr),h10,h11,h2.trans r2,h6.trans r6⟩

#print axioms embedded
end FormLang.Architecture.ServiceResidentWitnessElf.Packet
