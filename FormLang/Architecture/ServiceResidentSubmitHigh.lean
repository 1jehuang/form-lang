import FormLang.Architecture.ServiceResidentSubmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place byte_store_ne)
open Scrub.Low (byte)

variable {st d : Status} {c : Core} {i cx : Nat}

private theorem receiveHigh (t : Text c.base.m.mem) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0) (ax dx : Nat) (z f : Bool) :
    Trail st d 3 (point c 0x11e7b1 i ax cx dx z f)
      (point {c with base := store c.base (c.di-1) (d c.rx), rx := c.rx+1}
        0x11e7b8 i (Hello.sampled ax (d c.rx)) cx 0x3f8 z f) := by
  have prev : Enroll.prev c.di = c.di-1 := by unfold Enroll.prev; omega
  refine logStep (at_11e7b1 t) rfl (by unfold site; decide) rfl trivial ?_
  change Trail st d 2 (point c 0x11e7b4 i ax cx (c.r12 % 2^32) z f) _
  rw [show c.r12 % 2^32 = 0x3f8 by rw [data]]
  refine logStep (at_11e7b4 t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e7b5 t) rfl (by unfold site; decide) rfl
    (show row (Enroll.prev c.di) by unfold row; omega) ?_
  change Trail st d 0 (point {c with base := store c.base (Enroll.prev c.di) (Hello.sampled ax (d c.rx)).toUInt8, rx := c.rx+1} 0x11e7b8 i
    (Hello.sampled ax (d c.rx)) cx 0x3f8 z f) _
  rw [prev, Hello.low]; rfl

private theorem combineHigh (t : Text c.base.m.mem) (lo : 0x11c103 ≤ c.di)
    (hi : c.di < 0x11d1f0) (ax : Nat) (b : UInt8) (z f : Bool) :
    let l := byte c.base (c.di-2)
    Trail st d 4 (point c 0x11e7b8 i (Hello.sampled ax b) cx 0x3f8 z f)
      (point c 0x11e7c4 i (l + 256*b.toNat) cx l z f) := by
  have addr : before c.di 2 = c.di-2 := by unfold before; omega
  have lb : byte c.base (c.di-2) < 256 := Nat.mod_lt _ (by decide : 0 < 256^1)
  have hb := b.toNat_lt
  refine logStep (at_11e7b8 t) rfl (by unfold site; decide) rfl
    (show row (before c.di 2) by unfold row; omega) ?_
  refine logStep (at_11e7bc t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e7bf t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e7c2 t) rfl (by unfold site; decide) rfl trivial ?_
  let l := byte c.base (before c.di 2)
  change Trail st d 0 (point c 0x11e7c4 i
    ((((Hello.sampled ax b).toUInt8.toNat * 256)%2^32+l)%2^32) cx l z f) _
  unfold l
  rw [addr, Hello.low, show (b.toNat*256%2^32 + byte c.base (c.di-2))%2^32 =
    byte c.base (c.di-2) + 256*b.toNat by omega]; rfl

private theorem checkHigh (t : Text c.base.m.mem) (n dx : Nat) (z f : Bool)
    (bound : n < 2^32) :
    Trail st d 2 (point c 0x11e7c4 i n cx dx z f)
      (point c (if 268 < n then 0x11e450 else 0x11e7cf) i n cx dx
        (n == 268) (decide (n < 268))) := by
  refine logStep (at_11e7c4 t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e7c9 t) rfl (by unfold site; decide) rfl trivial ?_
  dsimp only [act, point]
  simp only [Nat.mod_eq_of_lt bound]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  split <;> split <;> first | rfl | omega

private theorem checkZero (t : Text c.base.m.mem) (n dx : Nat) (z f : Bool)
    (bound : n < 2^32) :
    Trail st d 2 (point c 0x11e7cf i n cx dx z f)
      (point c (if n = 0 then 0x11e51e else 0x11e7d7) i n cx dx (n == 0) false) := by
  refine logStep (at_11e7cf t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e7d1 t) rfl (by unfold site; decide) rfl trivial ?_
  dsimp only [act, point]
  simp only [Nat.mod_eq_of_lt bound]
  simp only [beq_iff_eq]
  split <;> rfl

private theorem startPayload (t : Text c.base.m.mem) (n dx : Nat) (z f : Bool)
    (bound : n < 2^32) :
    Trail st d 2 (point c 0x11e7d7 i n cx dx z f)
      (point {c with r8 := n, r11 := c.di} 0x11e7dd i n cx dx z f) := by
  refine logStep (at_11e7d7 t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e7da t) rfl (by unfold site; decide) rfl trivial ?_
  dsimp only [act, point]
  simp only [Nat.mod_eq_of_lt bound]; rfl

/-- Consume and store the high byte, reload the low byte from live memory,
then reject oversized lengths or select the empty or nonempty path. -/
theorem high (t : Text c.base.m.mem) (data : c.r12 = 0x3f8)
    (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0) :
    let n := Scrub.Low.byte c.base (c.di-2) + 256*(d c.rx).toNat
    let v := {c with base := store c.base (c.di-1) (d c.rx), rx := c.rx+1}
    At st d (if 268 < n then 9 else if n = 0 then 11 else 13) c 0x11e7b1 i cx
      (if 268 < n ∨ n = 0 then v else {v with r8 := n, r11 := c.di})
      (if 268 < n then 0x11e450 else if n = 0 then 0x11e51e else 0x11e7dd) i cx := by
  intro n v ax dx z f
  have live : Text v.base.m.mem := t.byte (p := c.di-1) (by omega) (by omega) (d c.rx)
  have same : byte v.base (v.di-2) = byte c.base (c.di-2) :=
    byte_store_ne c.base (c.di-1) (d c.rx) (c.di-2) (by omega)
  have bound : n < 2^32 := by
    have lb : byte c.base (c.di-2) < 256 := Nat.mod_lt _ (by decide : 0 < 256^1)
    have hb := (d c.rx).toNat_lt
    unfold n; omega
  have a := receiveHigh (st := st) (d := d) (i := i) (cx := cx) t data lo hi ax dx z f
  have b := combineHigh (c := v) (st := st) (d := d) (i := i) (cx := cx) live lo hi ax (d c.rx) z f
  dsimp only at b
  rw [same] at b
  have g := (a.join b).join (checkHigh (c := v) live n _ z f bound)
  by_cases big : 268 < n
  · rw [ite_eq_left big] at g
    rw [ite_eq_left big, ite_eq_left (Or.inl big), ite_eq_left big]
    exact ⟨_,_,_,_,g⟩
  rw [ite_eq_right big] at g
  rw [ite_eq_right big, ite_eq_right big]
  have e := g.join (checkZero (c := v) live n _ _ _ bound)
  by_cases empty : n = 0
  · rw [ite_eq_left empty] at e
    rw [ite_eq_left empty, ite_eq_left (Or.inr empty), ite_eq_left empty]
    exact ⟨_,_,_,_,e⟩
  rw [ite_eq_right empty] at e
  rw [ite_eq_right empty, ite_eq_right (not_or_intro big empty), ite_eq_right empty]
  exact ⟨_,_,_,_,e.join (startPayload (c := v) live n _ _ _ bound)⟩

#print axioms high

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
