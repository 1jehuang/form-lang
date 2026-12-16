import FormLang.Architecture.ServiceResidentEnrollField

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked (store)

variable {c : Core} {n : Nat}

/-- Receive one epoch byte and fetch the copy, comparison and branch from updated RAM. -/
theorem epoch_byte (t : Text c.base.m.mem) (st d : Status) (i : Nat)
    (span : Field.epoch.Span c n) (pos : 0 < n) :
    Path st d Field.epoch.length c Field.epoch.transfer i
      (Field.epoch.move c (Field.epoch.data c d)) (Field.epoch.after n) i := by
  change 0x11b800 ≤ c.r8 ∧ c.r8+n = c.r10 ∧ c.r10 ≤ 0x11b900 at span
  have live := t.byte (p := c.r8) (Or.inr (by omega)) (d c.rx)
  intro ax cx dx z f
  refine ⟨Hello.sampled ax (d c.rx), cx, 0x3f8, c.r8+1 == c.r10, f, ?_⟩
  refine logStep (at_11e345 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e349 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e34e t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e34f t) rfl (by decide) rfl ?_ ?_
  · change 0x11b800 ≤ prev ((c.r8+1)%2^64) ∧ prev ((c.r8+1)%2^64) < 0x11b900
    unfold prev
    omega
  let p := (c.r8+1)%2^64
  change Trail st d 3 (point {c with
    r8 := p, rx := c.rx+1,
    base := store c.base (prev p) (Hello.sampled ax (d c.rx)).toUInt8}
    0x11e353 i (Hello.sampled ax (d c.rx)) cx 0x3f8 (p == 0) f) _
  rw [Hello.low, show prev p = c.r8 by unfold prev p; omega,
    show p = c.r8+1 by unfold p; omega]
  refine logStep (at_11e353 live) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e356 live) rfl (by decide) rfl trivial ?_
  change Trail st d 1 (point (Field.epoch.move c (d c.rx)) 0x11e359 i
    (Hello.sampled ax (d c.rx)) cx 0x3f8 (c.r8+1 == c.r10) f) _
  refine logStep (at_11e359 live) rfl (by decide) rfl trivial ?_
  let out := fun pc => point (Field.epoch.move c (d c.rx)) pc i
    (Hello.sampled ax (d c.rx)) cx 0x3f8 (c.r8+1 == c.r10) f
  change (if c.r8+1 == c.r10 then out 0x11e35f else out (jump 0x11e35f true 135)) =
    out (Field.epoch.after n)
  rw [show jump 0x11e35f true 135 = Field.epoch.beginAt by decide]
  by_cases last : n = 1
  · rw [ite_eq_left (by rw [beq_iff_eq]; omega), Field.after, ite_eq_left last]
    rfl
  · rw [ite_eq_right (by rw [beq_iff_eq]; omega), Field.after, ite_eq_right last]

#print axioms epoch_byte
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
