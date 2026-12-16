import FormLang.Architecture.ServiceResidentEnrollField

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResidentPacked (store)

variable {c : Core} {n : Nat}

/-- Receive one fuel byte and branch on the incremented pointer in the linked projection. -/
theorem fuel_byte (t : Text c.base.m.mem) (st d : Status) (i : Nat)
    (span : Field.fuel.Span c n) (pos : 0 < n) :
    Path st d Field.fuel.length c Field.fuel.transfer i
      (Field.fuel.move c (Field.fuel.data c d)) (Field.fuel.after n) i := by
  change 0x11b800 ≤ c.r11 ∧ c.r11+n = c.bp ∧ c.bp ≤ 0x11b900 at span
  have live := t.byte (p := c.r11) (by omega) (d c.rx)
  intro ax cx dx z f
  refine ⟨Hello.sampled ax (d c.rx), cx, 0x3f8, c.r11+1 == c.bp, f, ?_⟩
  refine logStep (at_11e2fa t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e2fe t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e303 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e304 t) rfl (by decide) rfl ?_ ?_
  · change 0x11b800 ≤ prev ((c.r11+1)%2^64) ∧ prev ((c.r11+1)%2^64) < 0x11b900
    unfold prev
    omega
  let p := (c.r11+1)%2^64
  change Trail st d 2 (point {c with
    r11 := p, rx := c.rx+1,
    base := store c.base (prev p) (Hello.sampled ax (d c.rx)).toUInt8}
    0x11e308 i (Hello.sampled ax (d c.rx)) cx 0x3f8 (p == 0) f) _
  rw [Hello.low, show prev p = c.r11 by unfold prev p; omega,
    show p = c.r11+1 by unfold p; omega]
  refine logStep (at_11e308 live) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e30b live) rfl (by decide) rfl trivial ?_
  let out := fun pc => point (Field.fuel.move c (d c.rx)) pc i
    (Hello.sampled ax (d c.rx)) cx 0x3f8 (c.r11+1 == c.bp) f
  change (if c.r11+1 == c.bp then out 0x11e30d else out (jump 0x11e30d false 86)) =
    out (Field.fuel.after n)
  simp only [beq_iff_eq, show c.r11+1 = c.bp ↔ n = 1 by omega, Field.after]
  split <;> rfl

#print axioms fuel_byte
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
