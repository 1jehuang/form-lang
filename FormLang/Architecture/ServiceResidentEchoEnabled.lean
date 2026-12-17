import FormLang.Architecture.ServiceResidentEchoOutstanding

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem firstFits {i o h b bs es u}
    (run : Sys.KResident.Session i o h (b::bs) es u) : b.mask < 2^16 := by
  cases run with
  | run _ trace =>
    cases trace with
    | turn ok _ => exact ok.maskFits

theorem enabled {ram origin f h b bs t u n st j y v z rs xs a k}
    (r : Issue.Result ram origin f h b bs t u n st j y v z rs xs a k)
    (pick : Submit.Picked h b y v)
    (run : Sys.KResident.Session t.input t.output h (b::bs) t.entries u) :
    Packet.Each Enabled t.entries xs := by
  apply ordered r.path
  obtain ⟨_, _, _, _, _, p, _⟩ := pick.first
  obtain ⟨_, ret, _⟩ := p.call
  rw [returned ret]
  exact firstFits run

#print axioms enabled
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
