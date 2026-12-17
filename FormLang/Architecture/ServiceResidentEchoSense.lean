import FormLang.Architecture.ServiceResidentEchoShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

variable {c : Core} {st d : Status} {i r cx : Nat}

private def testPC : Check → Nat
  | .nonce => 0x11ea42 | .first => 0x11e0e6 | .retry => 0x11e102

private theorem sense (w : Check) (t : Text c.base.m.mem) (ax dx : Nat) (z : Bool) :
    Trail st d 4 (point c w.pc i r ax cx dx z)
      (point c (if st i &&& 0x1e == 0 then testPC w else if w = .nonce then 0x11ea59 else w.bad)
        (i+1) r (Hello.sampled ax (st i)) cx 0x3fd (st i &&& 0x1e == 0)) := by
  cases w
  · refine logStep (at_11ea4f t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11ea54 t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11ea55 t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11ea57 t) rfl (by unfold Site; decide) rfl trivial ?_
    simp only [Trail, act, point, readPort, Nat.reduceMod, BEq.rfl, ite_true, Hello.low]
    split <;> rfl
  · refine logStep (at_11e0dc t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11e0e1 t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11e0e2 t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11e0e4 t) rfl (by unfold Site; decide) rfl trivial ?_
    simp only [Trail, act, point, readPort, Nat.reduceMod, BEq.rfl, ite_true, Hello.low]
    split <;> rfl
  · refine logStep (at_11e0f8 t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11e0fd t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11e0fe t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11e100 t) rfl (by unfold Site; decide) rfl trivial ?_
    simp only [Trail, act, point, readPort, Nat.reduceMod, BEq.rfl, ite_true, Hello.low]
    split <;> rfl

private theorem clean (w : Check) (t : Text c.base.m.mem) (a : st i &&& 0x1e = 0) :
    PollAt st d 6 c w.pc i r cx (if st i &&& 1 == 0 then w.quiet else w.hit) (i+1) cx := by
  intro ax dx z
  have h := sense (st := st) (d := d) (i := i) (r := r) (cx := cx) w t ax dx z
  simp only [a, BEq.rfl, ite_true] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, st i &&& 1 == 0, h.join (k := 2) ?_⟩
  cases w
  · refine logStep (at_11ea42 t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11ea44 t) rfl (by unfold Site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low]
    split <;> rfl
  · refine logStep (at_11e0e6 t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11e0e8 t) rfl (by unfold Site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low]
    split <;> rfl
  · refine logStep (at_11e102 t) rfl (by unfold Site; decide) rfl trivial ?_
    refine logStep (at_11e104 t) rfl (by unfold Site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low]
    split <;> rfl

theorem hit (w : Check) (t : Text c.base.m.mem) (a : Traffic.Ready st false i) :
    PollAt st d 6 c w.pc i r cx w.hit (i+1) cx := by
  have m : st i &&& 1 ≠ 0 := a.2
  simpa only [beq_iff_eq, ite_eq_right m] using clean (d := d) (r := r) (cx := cx) w t a.1

theorem quiet (w : Check) (t : Text c.base.m.mem) (a : st i &&& 0x1e = 0 ∧ st i &&& 1 = 0) :
    PollAt st d 6 c w.pc i r cx w.quiet (i+1) cx := by
  simpa only [a.2, BEq.rfl, ite_true] using clean (d := d) (r := r) (cx := cx) w t a.1

theorem bad (w : Check) (t : Text c.base.m.mem) (a : st i &&& 0x1e ≠ 0) :
    PollAt st d (if w = .nonce then 5 else 4) c w.pc i r cx w.bad (i+1) cx := by
  intro ax dx z
  have h := sense (st := st) (d := d) (i := i) (r := r) (cx := cx) w t ax dx z
  simp only [beq_iff_eq, ite_eq_right a] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, st i &&& 0x1e == 0, ?_⟩
  cases w
  · refine h.join (k := 1) ?_
    refine logStep (at_11ea59 t) rfl (by unfold Site; decide) rfl trivial ?_
    simp only [Trail, act, point]; rfl
  · exact h
  · exact h

#print axioms hit
#print axioms quiet
#print axioms bad

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
