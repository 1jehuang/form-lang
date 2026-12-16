import FormLang.Architecture.ServiceResidentIssueRun
import FormLang.Architecture.ServiceResidentIssueLittle

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

private theorem compare_back {x : XSt} {i k : Nat} (t : Text x.m.mem) (idx : x.r 7 = k) :
    Trail i 2 ⟨0x11e666,x⟩ ⟨if k = 8 then 0x11e66c else 0x11e651, Gate.cmp x (x.r 7) 8⟩ := by
  let y := Gate.cmp x (x.r 7) 8
  have a : Trail i 1 ⟨0x11e666,x⟩ ⟨0x11e66a,y⟩ :=
    Issue.fire (i := i) (x := x) (at_11e666 t) (by decide) trivial
  have b : Trail i 1 ⟨0x11e66a,y⟩ ⟨if decide (x.r 7 = 8) then 0x11e66c else 0x11e651,y⟩ :=
    Issue.fire (i := i) (x := y) (at_11e66a t) (by decide) trivial
  simp only [idx, decide_eq_true_eq] at b
  exact a.join b

/-- One live byte iteration in the fixed 64-bit resident projection. -/
theorem load_byte {x : XSt} {i n : Nat} (t : Text x.m.mem) (hi : i < 16) (lt : n < 8)
    (si : x.r 6 = data i) (di : x.r 7 = n) (dx : x.r 2 = Admission.little 8 x (data i) n) :
    ∃ y : XSt, Trail i 7 ⟨0x11e651,x⟩ ⟨if n+1 = 8 then 0x11e66c else 0x11e651,y⟩ ∧
      y.m.mem = x.m.mem ∧ y.r 6 = data i ∧ y.r 7 = n+1 ∧
      y.r 2 = Admission.little 8 x (data i) (n+1) ∧ y.r 8 = x.r 8 ∧ y.r 9 = x.r 9 := by
  have addr : ptr x = data i + n := by
    unfold ptr
    rw [si,di,Nat.mod_eq_of_lt (by unfold data; omega)]
  have ok : Permit i x .load := by rw [Permit,addr]; omega
  let a := Packet.readByte x 0 (ptr x)
  let b := a.set 1 (8*a.r 7 % 2^32)
  let c := b.set 7 ((b.r 7+1)%2^64)
  let d := c.set 0 ((c.r 0 <<< (c.r 1%64)) % 2^64)
  let e := d.set 2 ((d.r 2 ||| d.r 0) % 2^64)
  have idx : e.r 7 = n+1 := by
    change (x.r 7+1)%2^64 = _
    rw [di,Nat.mod_eq_of_lt (by omega)]
  have value : e.r 2 = Admission.little 8 x (data i) (n+1) := by
    change (x.r 2 ||| ((byte x (ptr x) <<< ((8*x.r 7 % 2^32)%64)) % 2^64)) % 2^64 = _
    rw [dx,addr,di,Nat.mod_eq_of_lt (show 8*n < 2^32 by omega)]
    exact merge x (data i) n lt
  refine ⟨Gate.cmp e (e.r 7) 8,?_,rfl,si,idx,value,rfl,rfl⟩
  have s1 : Trail i 1 ⟨0x11e651,x⟩ ⟨0x11e655,a⟩ :=
    Issue.fire (i := i) (x := x) (at_11e651 t) (by decide) ok
  have s2 : Trail i 1 ⟨0x11e655,a⟩ ⟨0x11e65c,b⟩ :=
    Issue.fire (i := i) (x := a) (at_11e655 t) (by decide) trivial
  have s3 : Trail i 1 ⟨0x11e65c,b⟩ ⟨0x11e660,c⟩ :=
    Issue.fire (i := i) (x := b) (at_11e65c t) (by decide) trivial
  have s4 : Trail i 1 ⟨0x11e660,c⟩ ⟨0x11e663,d⟩ :=
    Issue.fire (i := i) (x := c) (at_11e660 t) (by decide) trivial
  have s5 : Trail i 1 ⟨0x11e663,d⟩ ⟨0x11e666,e⟩ :=
    Issue.fire (i := i) (x := d) (at_11e663 t) (by decide) trivial
  exact ((((s1.join s2).join s3).join s4).join s5).join (compare_back (x := e) t idx)

#print axioms load_byte

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
