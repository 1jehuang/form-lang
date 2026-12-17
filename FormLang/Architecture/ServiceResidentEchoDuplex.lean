import FormLang.Architecture.ServiceResidentEchoRows
import FormLang.Architecture.ServiceResidentEchoReplay
import FormLang.Architecture.ServiceResidentTransmitCausal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Replay TX and the consumed ACK prefix on one status tape, keeping the original suffix. -/
theorem Receipt.replay {ram f nonce st d j ops x e a v bank fs t n z k b}
    (p : Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (cut : run st d k (initial (Transmit.machine t) a.afterTX (cursor a) t.sent) = some b)
    (u w : Status) (status : ∀ m, a.first ≤ m → m < b.reads → u m = st m)
    (data : ∀ m, cursor a ≤ m → m < b.rx → w m = d m) :
    Transmit.Trail u a.cost (Transmit.initial v a.first a.out) t ∧
    Trail u w k (initial (Transmit.machine t) a.afterTX (cursor a) t.sent) b ∧
    Trail st d (n-k) b z := by
  obtain ⟨start, _, tx⟩ := p.sent.path.causal
  obtain ⟨stop, _, _, _, _, _, post, ack⟩ := p.ack.cut cut
  have lo : a.first ≤ a.afterTX := p.sent.reads ▸ start
  have hi : t.reads ≤ b.reads := p.sent.reads.symm ▸ stop
  exact ⟨tx u (fun m l h => status m l (Nat.lt_of_lt_of_le h hi)),
    ack u w (fun m l => status m (Nat.le_trans lo l)) data, post⟩

#print axioms Receipt.replay

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
