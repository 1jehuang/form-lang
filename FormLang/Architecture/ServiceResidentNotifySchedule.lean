import FormLang.Architecture.ServiceResidentNotifySweep
import FormLang.Architecture.ServiceResidentNotifyPartition
import FormLang.Architecture.ServiceResidentNotifyIndex

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
private theorem rounds {ram f h origin s x bs rs es z xs ops a k}
    (p : Issue.Trace ram f h origin s x bs rs es z xs ops a k) :
    Layout h.nonce (Traffic.rounds h s bs) es xs := by
  induction p with
  | stop => exact .stop _
  | turn t _ ih =>
    simp only [Traffic.rounds,Traffic.turn,List.append_assoc]
    exact .skip _ (sweep t.path.steps t.path.live.seq ih)

/-- A single walk fixes both the ACK stops and, for each drained batch,
the following NEXT stops. Startup and intake consume their real prefixes. -/
theorem timing {ram origin inputs h b bs t u n st j y v z rs xs a k}
    (r : Issue.Result ram origin inputs h b bs t u n st j y v z rs xs a k) :
    ∃ slots, Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Aligned h.nonce st j (Traffic.schedule h (b::bs)) t.entries xs slots := by
  refine partition ?_ (Transmit.layout r).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,eq,eq',_,_,front,tail⟩ := r.path.path
  rw [eq,eq',Traffic.schedule]
  apply Layout.skip
  simp only [Traffic.rounds,Traffic.turn,List.append_assoc]
  exact .skip _ (sweep front.steps front.live.seq (rounds tail.steps))

#print axioms timing

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
