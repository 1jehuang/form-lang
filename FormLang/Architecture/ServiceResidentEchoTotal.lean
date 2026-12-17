import FormLang.Architecture.ServiceResidentEchoPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Every field sequence has a finite plan, including when polling times out. -/
theorem total (v : Core) (st d : Status) (ws : List Field) (i r : Nat) :
    ∃ j l ok n, Plan st d v ws i r j l ok n := by
  induction ws generalizing i r with
  | nil => exact ⟨_, _, _, _, .done i r⟩
  | cons w ws ih =>
    obtain ⟨h, ok, ops, walk, _⟩ := ServiceResident.Abort.finite st i _
      (Traffic.receive_fixed (ServiceResident.Raw.window d r w.size))
    obtain ⟨bs, n, _, part⟩ := priced w.reader walk
    by_cases matched : ok = true ∧ bs = w.want v
    · rcases matched with ⟨rfl, rfl⟩
      obtain ⟨j, l, pass, k, tail⟩ := ih h (r + w.size)
      exact ⟨_, _, _, _, .move part tail⟩
    · exact ⟨_, _, _, _, .stop part matched⟩

#print axioms total

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
