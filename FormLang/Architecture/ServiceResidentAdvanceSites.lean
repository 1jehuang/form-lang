import FormLang.Architecture.ServiceResidentAdvanceRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {m : Prime.Mem} (c : Code m)
include c

/-- Live text agrees with the object already decoded by the scheduler proof. -/
theorem selector : linked m = true ∧ Backend.X64.Invoke.Decodes Sys.KReady.X64.program (body m) := by
  have h : body m = (resident.extract 0x18c40 0x18cef).data.toList :=
    by rw [body, c _ _ (by decide) (by decide),
      show 0x11ec40-0x106000 = 0x18c40 from rfl, show 0x18c40+175 = 0x18cef from rfl]
  rw [linked,h]
  exact ⟨beq_self_eq_true _,(Scheduler.linked.site .probe).2.2⟩

local macro "advance_site" : tactic =>
  `(tactic| (rw [fetch, c _ _ (by decide) (by decide), residentView.extract]; decide +kernel))

theorem at_11e541 : fetch m 0x11e541 = some (.offset,5) := by
  advance_site

theorem at_11e546 : fetch m 0x11e546 = some (.size,5) := by
  advance_site

theorem at_11e54b : fetch m 0x11e54b = some (.call 0x6f0,5) := by
  advance_site

theorem at_11eb05 : fetch m 0x11eb05 = some (.offset,5) := by
  advance_site

theorem at_11eb0a : fetch m 0x11eb0a = some (.size,5) := by
  advance_site

theorem at_11eb0f : fetch m 0x11eb0f = some (.spill,5) := by
  advance_site

theorem at_11eb14 : fetch m 0x11eb14 = some (.call 0x127,5) := by
  advance_site

theorem at_11eb19 : fetch m 0x11eb19 = some (.reload,4) := by
  advance_site

theorem at_11eb1d : fetch m 0x11eb1d = some (.test,3) := by
  advance_site

theorem at_11eb20 : fetch m 0x11eb20 = some (.jne 0x6d6,6) := by
  advance_site

#print axioms selector
#print axioms at_11e541
#print axioms at_11e546
#print axioms at_11e54b
#print axioms at_11eb05
#print axioms at_11eb0a
#print axioms at_11eb0f
#print axioms at_11eb14
#print axioms at_11eb19
#print axioms at_11eb1d
#print axioms at_11eb20

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
