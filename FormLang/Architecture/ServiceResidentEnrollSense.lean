import FormLang.Architecture.ServiceResidentEnrollPollPoint

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core} {st : Status} {i : Nat}

private theorem tested (t : Text c.base.m.mem) (q : Field) (d : Status)
    (ax k dx : Nat) (z f : Bool) :
    Trail st d 3 (point c q.sense i ax k dx z f)
      (point c (q.sense+8) (i+1) (Hello.sampled ax (st i)) k 0x3fd
        ((st i &&& 0x1e) == 0) f) := by
  cases q
  · refine logStep (at_11e289 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e28e t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e28f t) rfl (by decide) rfl trivial ?_
    simp only [Trail,act,point,show (0x3fd % 65536 == 0x3fd) = true by decide,ite_true,Hello.low]
  · refine logStep (at_11e2e9 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e2ee t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e2ef t) rfl (by decide) rfl trivial ?_
    simp only [Trail,act,point,show (0x3fd % 65536 == 0x3fd) = true by decide,ite_true,Hello.low]
  · refine logStep (at_11e37d t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e382 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e383 t) rfl (by decide) rfl trivial ?_
    simp only [Trail,act,point,show (0x3fd % 65536 == 0x3fd) = true by decide,ite_true,Hello.low]
  · refine logStep (at_11e339 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e33e t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e33f t) rfl (by decide) rfl trivial ?_
    simp only [Trail,act,point,show (0x3fd % 65536 == 0x3fd) = true by decide,ite_true,Hello.low]
  · refine logStep (at_11e3cd t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e3d2 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e3d3 t) rfl (by decide) rfl trivial ?_
    simp only [Trail,act,point,show (0x3fd % 65536 == 0x3fd) = true by decide,ite_true,Hello.low]

theorem sense_trail (t : Text c.base.m.mem) (q : Field) (d : Status) (ax k dx : Nat) (z f : Bool)
    (clean : st i &&& 0x1e = 0) : Trail st d 4 (point c q.sense i ax k dx z f)
      (saw q c (i+1) (Hello.sampled ax (st i)) k f) := by
  have h := tested (st := st) (i := i) t q d ax k dx z f
  rw [clean, beq_self_eq_true] at h
  refine Trail.join (k := 1) h ?_
  cases q
  · exact logStep (at_11e291 t) rfl (by decide) rfl trivial rfl
  · exact logStep (at_11e2f1 t) rfl (by decide) rfl trivial rfl
  · exact logStep (at_11e385 t) rfl (by decide) rfl trivial rfl
  · exact logStep (at_11e341 t) rfl (by decide) rfl trivial rfl
  · exact logStep (at_11e3d5 t) rfl (by decide) rfl trivial rfl

theorem bad_trail (t : Text c.base.m.mem) (q : Field) (d : Status) (ax k dx : Nat) (z f : Bool)
    (error : st i &&& 0x1e ≠ 0) : Trail st d (4 + if q.tx then 1 else 0)
      (point c q.sense i ax k dx z f)
      (point c q.errorPC (i+1) (Hello.sampled ax (st i)) k 0x3fd false f) := by
  have h := tested (st := st) (i := i) t q d ax k dx z f
  rw [beq_eq_false_iff_ne.mpr error] at h
  rw [show 4 = 3 + 1 from rfl, Nat.add_assoc]
  refine Trail.join h ?_
  cases q
  · exact logStep (at_11e291 t) rfl (by decide) rfl trivial rfl
  · exact logStep (at_11e2f1 t) rfl (by decide) rfl trivial rfl
  · exact logStep (at_11e385 t) rfl (by decide) rfl trivial rfl
  · refine logStep (at_11e341 t) rfl (by decide) rfl trivial ?_
    change Trail st d 1 (point c 0x11e343 (i+1) (Hello.sampled ax (st i)) k 0x3fd false f) _
    exact logStep (at_11e343 t) rfl (by decide) rfl trivial rfl
  · refine logStep (at_11e3d5 t) rfl (by decide) rfl trivial ?_
    change Trail st d 1 (point c 0x11e3d7 (i+1) (Hello.sampled ax (st i)) k 0x3fd false f) _
    refine logStep (at_11e3d7 t) rfl (by decide) rfl trivial ?_
    simp [Trail, act, point, jump, Field.errorPC]

theorem sense (t : Text c.base.m.mem) (q : Field) (d : Status) (ax k dx : Nat) (z f : Bool)
    (clean : st i &&& 0x1e = 0) : run st d 4 (point c q.sense i ax k dx z f) =
      some (saw q c (i+1) (Hello.sampled ax (st i)) k f) :=
  (sense_trail t q d ax k dx z f clean).run

theorem bad (t : Text c.base.m.mem) (q : Field) (d : Status) (ax k dx : Nat) (z f : Bool)
    (error : st i &&& 0x1e ≠ 0) : run st d (4 + if q.tx then 1 else 0)
      (point c q.sense i ax k dx z f) =
      some (point c q.errorPC (i+1) (Hello.sampled ax (st i)) k 0x3fd false f) :=
  (bad_trail t q d ax k dx z f error).run

#print axioms sense_trail
#print axioms sense
#print axioms bad_trail
#print axioms bad

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
