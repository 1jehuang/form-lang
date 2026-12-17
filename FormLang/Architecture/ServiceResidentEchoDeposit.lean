import FormLang.Architecture.ServiceResidentEchoShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem deposit (w : Reader) {c : Core} {st d : Status} {i r n : Nat}
    (a : Cursor w c (n+1)) :
    At st d w.ticks c w.readPC i r (w.move c [d r]) (w.head n) i (r+1) := by
  intro ax cx dx z
  have stop := a.stop
  cases w
  · have h := a.inlineN rfl
    change c.si = c.di + (n+1) at stop
    have bump : (c.di+1)%2^64 = c.di+1 := Nat.mod_eq_of_lt (by omega)
    have addr : Enroll.prev ((c.di+1)%2^64) = c.di := by unfold Enroll.prev; omega
    have cmp : (c.di+1 == c.si) = decide (n = 0) := by
      rw [Bool.eq_iff_iff,  beq_iff_eq, decide_eq_true_eq]; omega
    have live := Text.put (x := c.base) a.text
      (p := Enroll.prev ((c.di+1)%2^64)) (by omega) (Hello.sampled ax (d r)).toUInt8
    refine ⟨Hello.sampled ax (d r),cx,0x3f8,decide (n = 0),?_⟩
    refine logStep (at_11ea82 a.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ea86 a.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ea8b a.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ea8c a.text) rfl (by decide) rfl ?_ ?_
    · simp only [Permit, act, point, readPort, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ite_false, addr]
      omega
    refine logStep (at_11ea8f live) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ea92 live) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, readPort, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ite_false,
      Hello.low, show Enroll.prev (c.di+1) = c.di by rw [← bump]; exact addr, bump, cmp, Reader.move, Reader.addr, fill, Reader.head, decide_eq_true_eq]
    split <;> rfl
  · obtain ⟨zero,h⟩ := a.sub rfl
    change c.r12 = c.bp + (n+1) at stop
    have bump : (c.bp+1)%2^64 = c.bp+1 := Nat.mod_eq_of_lt (by omega)
    have addr : Enroll.prev ((c.bp+1)%2^64) = c.bp := by unfold Enroll.prev; omega
    have cmp : (c.bp+1 == c.r12) = decide (n = 0) := by
      rw [Bool.eq_iff_iff,  beq_iff_eq, decide_eq_true_eq]; omega
    have live := Text.put (x := c.base) a.text
      (p := Enroll.prev ((c.bp+1)%2^64)) (by omega) (Hello.sampled ax (d r)).toUInt8
    refine ⟨Hello.sampled ax (d r),cx,0x3f8,decide (n = 0),?_⟩
    refine logStep (at_11e138 a.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e13c a.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e141 a.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e142 a.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e144 a.text) rfl (by decide) rfl ?_ ?_
    · simp only [Permit, act, point, readPort, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ite_false, addr]
      omega
    refine logStep (at_11e147 live) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e14a live) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, readPort, Nat.reduceMod, Nat.reduceBEq, Bool.false_eq_true, ite_false,
      Hello.low, show Enroll.prev (c.bp+1) = c.bp by rw [← bump]; exact addr, bump, cmp, Reader.move, Reader.addr, fill, Reader.head, ← zero, decide_eq_true_eq]
    split <;> rfl

#print axioms deposit

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
