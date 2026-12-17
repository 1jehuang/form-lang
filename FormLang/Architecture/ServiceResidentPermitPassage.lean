import FormLang.Architecture.ServiceResidentPermitScheduler

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem passage {origin x e c gs z y} (p : Advance.Passage origin x e c gs z y) :
    y.r 15 = (Echo.machine z).r 15 := by
  have result := p.result
  cases gs with
  | nil =>
    obtain ⟨_, miss, rfl⟩ := Advance.Vacant.miss result
    have h := returned miss.call
    exact h
  | cons => exact picked (Advance.Chosen.pick result)

#print axioms passage

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
