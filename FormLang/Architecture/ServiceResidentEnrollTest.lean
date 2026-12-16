import FormLang.Architecture.ServiceResidentEnrollPollPoint

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core}

theorem test_trail (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax k : Nat) (f : Bool)
    (b : UInt8) : Trail st d 2 (saw q c i (Hello.sampled ax b) k f)
      (if b &&& (if q.tx then 0x20 else 1) = 0 then quiet q c i (Hello.sampled ax b) k f
        else pending q c i (Hello.sampled ax b) k f) := by
  cases q
  case' mask =>
    refine logStep (at_11e280 t) rfl (by decide) rfl trivial (logStep (at_11e282 t) rfl (by decide) rfl trivial ?_)
  case' epoch =>
    refine logStep (at_11e2e0 t) rfl (by decide) rfl trivial (logStep (at_11e2e2 t) rfl (by decide) rfl trivial ?_)
  case' fuel =>
    refine logStep (at_11e370 t) rfl (by decide) rfl trivial (logStep (at_11e372 t) rfl (by decide) rfl trivial ?_)
  case' ready =>
    refine logStep (at_11e330 t) rfl (by decide) rfl trivial (logStep (at_11e332 t) rfl (by decide) rfl trivial ?_)
  case' echo =>
    refine logStep (at_11e3c0 t) rfl (by decide) rfl trivial (logStep (at_11e3c2 t) rfl (by decide) rfl trivial ?_)
  all_goals
    simp only [Trail, act, saw, point, Hello.low, Field.tx, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    split <;> rename_i h
    · rw [beq_iff_eq.mpr h]; rfl
    · rw [beq_eq_false_iff_ne.mpr h]; rfl

theorem setup_trail (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax cx dx : Nat)
    (z f : Bool) : Trail st d 2 (point c q.beginAt i ax cx dx z f)
      (point c q.sense i ax 1000000 dx z f) := by
  cases q
  · exact logStep (at_11e271 t) rfl (by decide) rfl trivial (logStep (at_11e276 t) rfl (by decide) rfl trivial rfl)
  · exact logStep (at_11e2d8 t) rfl (by decide) rfl trivial (logStep (at_11e2dd t) rfl (by decide) rfl trivial rfl)
  · exact logStep (at_11e363 t) rfl (by decide) rfl trivial (logStep (at_11e368 t) rfl (by decide) rfl trivial rfl)
  · exact logStep (at_11e321 t) rfl (by decide) rfl trivial (logStep (at_11e326 t) rfl (by decide) rfl trivial rfl)
  · exact logStep (at_11e3b3 t) rfl (by decide) rfl trivial (logStep (at_11e3b8 t) rfl (by decide) rfl trivial rfl)

theorem test (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax k : Nat) (f : Bool)
    (b : UInt8) : run st d 2 (saw q c i (Hello.sampled ax b) k f) =
      some (if b &&& (if q.tx then 0x20 else 1) = 0 then quiet q c i (Hello.sampled ax b) k f
        else pending q c i (Hello.sampled ax b) k f) :=
  (test_trail t q st d i ax k f b).run

theorem setup (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax cx dx : Nat)
    (z f : Bool) : run st d 2 (point c q.beginAt i ax cx dx z f) =
      some (point c q.sense i ax 1000000 dx z f) :=
  (setup_trail t q st d i ax cx dx z f).run

#print axioms test_trail
#print axioms test
#print axioms setup_trail
#print axioms setup

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
