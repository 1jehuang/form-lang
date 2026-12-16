import FormLang.Architecture.ServiceResidentDoneShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st : Status} {c : Core} {i cx : Nat}

theorem pointer (w : Field) (t : Text c.base.m.mem) :
    At st 1 c w.start i cx (init c w) w.beginPC i cx := by
  intro ax dx z f
  refine ⟨ax, dx, z, f, ?_⟩
  cases w with
  | banner => exact logStep (at_11e989 t) rfl (by decide) rfl trivial rfl
  | count => exact logStep (at_11eb7f t) rfl (by decide) rfl trivial rfl

theorem limit (w : Field) (t : Text c.base.m.mem) :
    At st 2 c w.beginPC i cx (attempted c 0) w.poll i cx := by
  intro ax dx z f
  refine ⟨ax, dx, z, f, ?_⟩
  cases w with
  | banner =>
    refine logStep (at_11e98e t) rfl (by decide) rfl trivial ?_
    exact logStep (at_11e993 t) rfl (by decide) rfl trivial rfl
  | count =>
    refine logStep (at_11eb84 t) rfl (by decide) rfl trivial ?_
    exact logStep (at_11eb89 t) rfl (by decide) rfl trivial rfl

theorem success (t : Text c.base.m.mem) :
    At st 2 c 0x11ec0f i cx c 0x11e450 i 1 := by
  intro ax dx z f
  refine ⟨ax, dx, z, f, ?_⟩
  refine logStep (at_11ec0f t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11ec14 t) rfl (by decide) rfl trivial ?_
  change point c (Enroll.jump (0x11ec14 + 5) true 1993) i ax 1 dx z f = point c 0x11e450 i ax 1 dx z f
  rw [show Enroll.jump (0x11ec14 + 5) true 1993 = 0x11e450 by decide]

#print axioms pointer
#print axioms limit
#print axioms success

end FormLang.Architecture.ServiceResidentWitnessElf.Done
