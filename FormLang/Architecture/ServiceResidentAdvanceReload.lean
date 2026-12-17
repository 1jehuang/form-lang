import FormLang.Architecture.ServiceResidentAdvanceRoute
import FormLang.Architecture.ServiceResidentAdvanceSites

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem reloaded {y : XSt} (code : Code y.m.mem) (sp : y.r RSP = 0x11af90)
    (zero : y.r 0 = 0) (spill : y.m.mem 0x11af98 % 2^32 = 0) :
    Span 3 (.caller ⟨0x11eb19,y⟩) (.caller ⟨0x11eb26,exec1 (.test 0) (reload y)⟩) ∧
    (reload y).r 1 = 0 := by
  have z : (reload y).r 0 = 0 := zero
  have flag : (exec1 (.test 0) (reload y)).zf = true := by simp [exec1,z]
  constructor
  · refine Span.join (n := 1) (k := 2) (t := .caller ⟨0x11eb1d,reload y⟩)
      (Span.one sp ?_ (fun _ _ _ => rfl)) ?_
    · simp only [step, ite_eq_right (show ¬exit 0x11eb19 by decide), at_11eb19 code]; rfl
    refine Span.join (n := 1) (k := 1) (t := .caller ⟨0x11eb20,exec1 (.test 0) (reload y)⟩)
      (Span.one sp ?_ (fun _ _ _ => rfl)) (Span.one sp ?_ (fun _ _ _ => rfl))
    · have site := at_11eb1d (m := (reload y).m.mem) code
      simp only [step, ite_eq_right (show ¬exit 0x11eb1d by decide), site, act, exec1, z]
      <;> rfl
    · have site := at_11eb20 (m := (exec1 (.test 0) (reload y)).m.mem) code
      simp only [step, ite_eq_right (show ¬exit 0x11eb20 by decide), site, act, flag]
      <;> rfl
  · change y.m.mem (slot y) % 2^32 = 0
    rw [slot,sp]; exact spill

#print axioms reloaded
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
