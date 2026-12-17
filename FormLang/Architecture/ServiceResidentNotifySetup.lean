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

theorem pointer (w : Field) (t : Ready c) :
    At st 1 c w.start i cx (init c w) w.beginPC i cx := by
  intro ax dx z f
  refine ⟨ax, dx, z, f, ?_⟩
  cases w with
  | banner => exact logStep (at_11eb26 t.code) rfl (by decide) rfl trivial rfl
  | count => exact logStep (at_11ebc5 t.code) rfl (by decide) rfl trivial rfl

theorem limit (w : Field) (t : Ready c) :
    At st 2 c w.beginPC i cx (attempted c 0) w.poll i cx := by
  intro ax dx z f
  refine ⟨ax, dx, z, f, ?_⟩
  cases w with
  | banner =>
    refine logStep (at_11eb2b t.code) rfl (by decide) rfl trivial ?_
    exact logStep (at_11eb30 t.code) rfl (by decide) rfl trivial rfl
  | count =>
    refine logStep (at_11ebca t.code) rfl (by decide) rfl trivial ?_
    exact logStep (at_11ebcf t.code) rfl (by decide) rfl trivial rfl

theorem success (t : Ready c) :
    At st 3 c 0x11ec30 i cx {c with bp := (c.sp+0x3e)%2^64} 0x11e428 i 1 := by
  intro ax dx z f
  refine ⟨ax, dx, z, f, ?_⟩
  refine logStep (at_11ec30 t.code) rfl (by decide) rfl trivial ?_
  change Trail st 2 (point c (Enroll.jump (0x11ec30 + 5) true 2071) i ax cx dx z f) _
  rw [show Enroll.jump (0x11ec30 + 5) true 2071 = 0x11e41e by decide]
  refine logStep (at_11e41e t.code) rfl (by decide) rfl trivial ?_
  exact logStep (at_11e423 t.code) rfl (by decide) rfl trivial rfl

#print axioms pointer
#print axioms limit
#print axioms success

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
