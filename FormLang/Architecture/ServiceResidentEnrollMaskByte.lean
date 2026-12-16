import FormLang.Architecture.ServiceResidentEnrollField

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core} {n : Nat}

/-- Receive one mask byte and branch on the advanced destination pointer. -/
theorem mask_byte (t : Text c.base.m.mem) (st d : Status) (i : Nat)
    (span : Field.mask.Span c n) (pos : 0 < n) :
    Path st d Field.mask.length c Field.mask.transfer i
      (Field.mask.move c (Field.mask.data c d)) (Field.mask.after n) i := by
  obtain ⟨sp, lo, stop⟩ := span
  have live := t.byte (p := c.di) (Or.inl (by omega)) (d c.rx)
  have bump : (c.di+1)%2^64 = c.di+1 := Nat.mod_eq_of_lt (by omega)
  have addr : prev (c.di+1) = c.di := by unfold prev; omega
  have limit : (c.sp+0x3e)%2^64 = 0x11afce := by rw [sp]
  have cmp : (c.di+1 == 0x11afce) = (n == 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  intro ax cx dx z f
  refine ⟨0x11afce,cx,0x3f8,n == 1,f,?_⟩
  refine fire (at_11e29f t) rfl (by decide) rfl ?_
  refine fire (at_11e2a3 t) rfl (by decide) rfl ?_
  refine fire (at_11e2a8 t) rfl (by decide) rfl ?_
  refine fire (at_11e2a9 t) rfl (by decide) rfl ?_
  change run st d 3 (point {c with
    di := (c.di+1)%2^64, rx := c.rx+1,
    base := ServiceResidentPacked.store c.base (prev ((c.di+1)%2^64))
      (Hello.sampled ax (d c.rx)).toUInt8} 0x11e2ac i (Hello.sampled ax (d c.rx)) cx
      0x3f8 ((c.di+1)%2^64 == 0) f) = _
  rw [bump, addr, Hello.low]
  refine fire (at_11e2ac live) rfl (by decide) rfl ?_
  refine fire (at_11e2b1 live) rfl (by decide) rfl ?_
  refine fire (at_11e2b4 live) rfl (by decide) rfl ?_
  simp only [run, act, point, limit, cmp, beq_iff_eq, Field.after]
  split <;> rfl

#print axioms mask_byte
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
