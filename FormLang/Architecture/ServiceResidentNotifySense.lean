import FormLang.Architecture.ServiceResidentNotifySites
import FormLang.Architecture.ServiceResidentNotifyRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

variable {st : Status} {c : Core} {i cx : Nat}

private theorem tested (w : Field) (t : Ready c)
    (ax dx : Nat) (z f : Bool) : Trail st 3 (point c w.poll i ax cx dx z f)
      (point c (w.poll+(if w = .banner then 5 else 8)) (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 0x1e) == 0) f) := by
  cases w with
  | banner =>
    refine logStep (at_11eb45 t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eb47 t.code) rfl (by decide) (by simp [port, Done.port, act, point, t.bx]) trivial ?_
    refine logStep (at_11eb48 t.code) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, Done.act, point, Hello.low, t.bx] <;> rfl
  | count =>
    refine logStep (at_11ebe5 t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ebea t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ebeb t.code) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, Done.act, point, Hello.low]
    rfl

private def txBranch : Field → Nat
  | .banner => 0x11eb3a
  | .count => 0x11ebda

private theorem checkedTx (w : Field) (t : Ready c)
    (clean : st i &&& 0x1e = 0) (ax dx : Nat) (z f : Bool) :
    Trail st 5 (point c w.poll i ax cx dx z f)
      (point c (txBranch w) (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 0x20) == 0) f) := by
  have h := tested (st := st) (i := i) (cx := cx) w t ax dx z f
  rw [clean, beq_self_eq_true] at h
  refine Trail.join (k := 2) h ?_
  cases w with
  | banner =>
    refine logStep (at_11eb4a t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eb38 t.code) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, Done.act, point, ite_true, Hello.low]
    rfl
  | count =>
    refine logStep (at_11ebed t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ebd8 t.code) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, Done.act, point, ite_true, Hello.low]
    rfl

theorem hit (w : Field) (t : Ready c) (r : Traffic.Ready st true i) :
    At st 6 c w.poll i cx c w.emit (i+1) cx := by
  intro ax dx z f
  have h := checkedTx (st := st) (i := i) (cx := cx) w t r.1 ax dx z f
  rw [beq_eq_false_iff_ne.mpr (show st i &&& 0x20 ≠ 0 from r.2)] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,false,f,Trail.join (k := 1) h ?_⟩
  cases w with
  | banner =>
    refine logStep (at_11eb3a t.code) rfl (by decide) rfl trivial ?_
    rfl
  | count =>
    refine logStep (at_11ebda t.code) rfl (by decide) rfl trivial ?_
    rfl

theorem bad (w : Field) (t : Ready c) (r : st i &&& 0x1e ≠ 0) :
    At st 5 c w.poll i cx c 0x11e450 (i+1) cx := by
  intro ax dx z f
  have h := tested (st := st) (i := i) (cx := cx) w t ax dx z f
  rw [beq_eq_false_iff_ne.mpr r] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,false,f,Trail.join (k := 2) h ?_⟩
  cases w with
  | banner =>
    refine logStep (at_11eb4a t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eb4c t.code) rfl (by decide) rfl trivial ?_
    simp [Trail, act, Done.act, point, Field.poll, Enroll.jump]
  | count =>
    refine logStep (at_11ebed t.code) rfl (by decide) rfl trivial ?_
    refine logStep (at_11ebef t.code) rfl (by decide) rfl trivial ?_
    simp [Trail, act, Done.act, point, Field.poll, Enroll.jump]

theorem quiet (w : Field) (t : Ready c) (r : st i &&& 0x1e = 0 ∧ st i &&& 0x20 = 0) :
    At st 6 c w.poll i cx c w.afterTest (i+1) cx := by
  intro ax dx z f
  have h := checkedTx (st := st) (i := i) (cx := cx) w t r.1 ax dx z f
  rw [r.2, beq_self_eq_true] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,true,f,Trail.join (k := 1) h ?_⟩
  cases w with
  | banner =>
    refine logStep (at_11eb3a t.code) rfl (by decide) rfl trivial ?_
    rfl
  | count =>
    refine logStep (at_11ebda t.code) rfl (by decide) rfl trivial ?_
    rfl

#print axioms hit
#print axioms bad
#print axioms quiet

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
