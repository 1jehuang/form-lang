import FormLang.Architecture.ServiceResidentRefusalCall
import FormLang.Architecture.ServiceResidentRefusalFlag

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

/-- Recover the anchor for any served witness at the same terminal CPU in the fixed 64-bit projection. -/
theorem boot {ram cpu plan origin inputs st d j h b bs t u n p lo hi ie irq q v replies y ref k}
    (startup : Startup.Run ram cpu plan origin)
    (a : Packet.Dispatch ram origin inputs st d j h b bs t u n p lo hi)
    (actual : Relay.execute origin ie st d irq q = some (.active v,replies))
    (stop : Relay.Terminal (.active v))
    (s : Submit.Served ram origin inputs h b bs t u n st j y v ref k) :
    Anchor origin (Enroll.machine y) := by
  obtain ⟨_, _, _, v', _, _, _, _, _, eq, served, kept, _, l⟩ := Issue.launch startup a actual stop
  injection eq with same
  subst v'
  exact Anchor.same_call served s ⟨kept.saved, kept.text, Refusal.loaded l⟩

#print axioms boot

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
