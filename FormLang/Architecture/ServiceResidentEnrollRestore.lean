import FormLang.Architecture.ServiceResidentEnrollRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core}

theorem restore (t : Text c.base.m.mem) (q : Field) (st d : Status) (i : Nat) (error : Bool)
    (sp : c.sp = 0x11af90) :
    Path st d (if q = .mask then 0 else 2) c (if error then q.errorPC else q.timeoutPC) i
      (q.unwind c) 0x11e293 i := by
  have common : Path st d 2 c 0x11e2f3 i (Field.epoch.unwind c) 0x11e293 i := by
    intro ax cx dx z f
    refine ⟨ax,cx,dx,z,f,?_⟩
    refine logStep (at_11e2f3 t) rfl (by decide) rfl sp ?_
    exact logStep (at_11e2f8 t) rfl (by decide) rfl trivial rfl
  have fuelError : Path st d 2 c 0x11e387 i (Field.fuel.unwind c) 0x11e293 i := by
    intro ax cx dx z f
    refine ⟨ax,cx,dx,z,f,?_⟩
    refine logStep (at_11e387 t) rfl (by decide) rfl sp ?_
    change Trail st d 1 (point (Field.fuel.unwind c) 0x11e38c i ax cx dx z f) _
    refine logStep (at_11e38c t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, jump, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub]
  cases q with
  | mask => cases error <;> exact Path.refl st d c 0x11e293 i
  | fuel => cases error
            · exact common
            · exact fuelError
  | epoch | ready | echo => cases error <;> exact common

theorem ret_trail (t : Text c.base.m.mem) (st d : Status) (i ax cx dx : Nat) (z f : Bool)
    (sp : c.sp = 0x11af90) :
    Trail st d 4 (point c 0x11e293 i ax cx dx z f)
      (point {c with sp := 0x11b020} 0x1003da i 0 0 dx false f) := by
  refine logStep (at_11e293 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e295 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e29c t) rfl (by decide) rfl trivial ?_
  have released : (c.sp+0x88)%2^64 = 0x11b018 := by rw [sp]
  refine logStep (at_11e29e t) rfl (by decide) rfl released ?_
  simp only [Trail, act, point, released, t.slot]
  <;> rfl

theorem ret (t : Text c.base.m.mem) (st d : Status) (i ax cx dx : Nat) (z f : Bool)
    (sp : c.sp = 0x11af90) :
    run st d 4 (point c 0x11e293 i ax cx dx z f) =
      some (point {c with sp := 0x11b020} 0x1003da i 0 0 dx false f) :=
  (ret_trail t st d i ax cx dx z f sp).run

#print axioms ret_trail
#print axioms restore
#print axioms ret

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll