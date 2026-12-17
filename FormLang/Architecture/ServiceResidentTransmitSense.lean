import FormLang.Architecture.ServiceResidentTransmitPollSites

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

variable {st : Status} {c : Core} {i : Nat}

private theorem tested (w : Field) (t : Text c.base.m.mem) (p : Ports c.base)
    (ax dx : Nat) (z : Bool) : Trail st 3 (point c w.poll i ax dx z)
      (point c (w.poll+5) (i+1) (Hello.sampled ax (st i)) 0x3fd ((st i &&& 0x1e) == 0)) := by
  refine logStep (w.status_at t) rfl (by cases w <;> decide) rfl trivial ?_
  refine logStep (w.input_at t) rfl (by cases w <;> decide) ?_ trivial ?_
  · change (c.base.r 3 % 2^32 % 65536 == 0x3fd) = true
    rw [p.1]; rfl
  refine logStep (w.test_at t) rfl (by cases w <;> decide) rfl trivial ?_
  simp only [Trail, act, point, Hello.low, p.1]

private theorem checkedTx (w : Field) (t : Text c.base.m.mem) (p : Ports c.base)
    (clean : st i &&& 0x1e = 0) (ax dx : Nat) (z : Bool) :
    Trail st 5 (point c w.poll i ax dx z)
      (point c (w.poll-13+2) (i+1) (Hello.sampled ax (st i)) 0x3fd ((st i &&& 0x20) == 0)) := by
  have h := tested (st := st) (i := i) w t p ax dx z
  rw [clean, beq_self_eq_true] at h
  refine Trail.join (k := 2) h ?_
  refine logStep (w.clean_at t) rfl (by cases w <;> decide) rfl trivial ?_
  refine logStep (w.tx_at t) (by cases w <;> rfl) (by cases w <;> decide) rfl trivial ?_
  simp only [Trail, act, point, ite_true, Hello.low]
  cases w <;> rfl

theorem hit (w : Field) (t : Text c.base.m.mem) (p : Ports c.base) (r : Traffic.Ready st true i) :
    At st 6 c w.poll i c w.emit (i+1) := by
  intro ax dx z
  have h := checkedTx (st := st) (i := i) w t p r.1 ax dx z
  rw [beq_eq_false_iff_ne.mpr (show st i &&& 0x20 ≠ 0 from r.2)] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,false,Trail.join (k := 1) h ?_⟩
  refine logStep (w.emit_at t) rfl (by cases w <;> decide) rfl trivial ?_
  cases w <;> rfl

theorem bad (w : Field) (t : Text c.base.m.mem) (p : Ports c.base) (r : st i &&& 0x1e ≠ 0) :
    At st 5 c w.poll i c 0x11e77c (i+1) := by
  intro ax dx z
  have h := tested (st := st) (i := i) w t p ax dx z
  rw [beq_eq_false_iff_ne.mpr r] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,false,Trail.join (k := 2) h ?_⟩
  refine logStep (w.clean_at t) rfl (by cases w <;> decide) rfl trivial ?_
  refine logStep (w.error_at t) rfl (by cases w <;> decide) rfl trivial ?_
  cases w <;> simp [Trail, act, point, Field.poll, Enroll.jump]

theorem quiet (w : Field) (t : Text c.base.m.mem) (p : Ports c.base) (r : st i &&& 0x1e = 0 ∧ st i &&& 0x20 = 0) :
    At st 6 c w.poll i c (w.poll-9) (i+1) := by
  intro ax dx z
  have h := checkedTx (st := st) (i := i) w t p r.1 ax dx z
  rw [r.2, beq_self_eq_true] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,true,Trail.join (k := 1) h ?_⟩
  refine logStep (w.emit_at t) rfl (by cases w <;> decide) rfl trivial ?_
  cases w <;> rfl

#print axioms hit
#print axioms bad
#print axioms quiet

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
