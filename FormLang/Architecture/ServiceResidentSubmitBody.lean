import FormLang.Architecture.ServiceResidentSubmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

variable {st d : Status} {c : Core} {i cx : Nat}

/-- Receive one payload byte, then compare the advanced pointer to the end. -/
theorem body (t : Text c.base.m.mem) (data : c.r12 = 0x3f8)
    (lo : 0x11c100 ≤ c.r11) (hi : c.r11 < 0x11d1f0) (fit : c.di+c.r8 < 2^64) :
    At st d 7 c 0x11e505 i cx
      {c with base := store c.base c.r11 (d c.rx), rx := c.rx+1, r11 := c.r11+1}
      (if c.r11+1 = c.di+c.r8 then 0x11e51e else 0x11e7dd) i cx := by
  have live := t.byte lo hi (d c.rx)
  have bump : (c.r11+1)%2^64 = c.r11+1 := Nat.mod_eq_of_lt (by omega)
  have addr : Enroll.prev (c.r11+1) = c.r11 := by unfold Enroll.prev; omega
  intro ax dx z f
  refine ⟨c.di+c.r8, 0x3f8, c.r11+1 == c.di+c.r8, decide (c.r11+1 < c.di+c.r8), ?_⟩
  refine logStep (at_11e505 t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e509 t) rfl (by unfold site; decide) rfl trivial ?_
  change Trail st d 5 (point {c with r11 := (c.r11+1)%2^64} 0x11e50c i ax cx
    (c.r12%2^32) z f) _
  rw [show c.r12%2^32 = 0x3f8 by rw [data], bump]
  refine logStep (at_11e50c t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e50d t) rfl (by unfold site; decide) rfl ?_ ?_
  · change row (Enroll.prev (c.r11+1))
    rw [addr]
    exact ⟨lo,hi⟩
  change Trail st d 3 (point {c with
    r11 := c.r11+1, rx := c.rx+1,
    base := store c.base (Enroll.prev (c.r11+1)) (Hello.sampled ax (d c.rx)).toUInt8}
    0x11e511 i (Hello.sampled ax (d c.rx)) cx 0x3f8 z f) _
  rw [addr, Hello.low]
  refine logStep (at_11e511 live) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e515 live) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e518 live) rfl (by unfold site; decide) rfl trivial ?_
  let out := fun pc a => point {c with
    r11 := c.r11+1, rx := c.rx+1,
    base := store c.base c.r11 (d c.rx)} pc i a cx 0x3f8 (c.r11+1 == a) (decide (c.r11+1 < a))
  let e := (c.di+c.r8)%2^64
  change (if c.r11+1 == e then out 0x11e51e e else out 0x11e7dd e) =
    out (if c.r11+1 = c.di+c.r8 then 0x11e51e else 0x11e7dd) (c.di+c.r8)
  unfold e
  simp only [Nat.mod_eq_of_lt fit, beq_iff_eq]
  split <;> rfl

theorem setup (t : Text c.base.m.mem) :
    At st d 2 c 0x11e7dd i cx {c with si := 1000000} 0x11e7f9 i cx := by
  intro ax dx z f
  refine ⟨ax,dx,z,f,?_⟩
  refine logStep (at_11e7dd t) rfl (by unfold site; decide) rfl trivial ?_
  refine logStep (at_11e7e2 t) rfl (by unfold site; decide) rfl trivial ?_
  rfl

#print axioms body
#print axioms setup

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
