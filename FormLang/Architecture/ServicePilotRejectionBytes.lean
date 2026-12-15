import FormLang.Architecture.ServicePilotPollRejected

namespace FormLang.Architecture.ServicePilotPollRejected
open ServicePilotWireWindow (Bytes Block)
open ServicePilotWireStop (Cut)
open ServicePilotWireCut (received)
open ServicePilotPollStop (plan waits)
open ServicePilotWirePoll (Status)
open ServicePilotCutBytes (rxBytes)
open ServicePilotCutTx (owed)
open ServicePilotCapture (txBytes)
open ServicePilotMailExamples (serial)

variable {s : Status} {bs : Bytes} {c : Cut} {log : List Block} {unread : Bytes} {a : Cut} {j : Nat}

theorem Reached.suffix (r : Reached s bs c log unread a j) (done : waits c.reason = false)
    (tail : Bytes) : Reached s (received log ++ tail) c log tail a j := by
  obtain ⟨candidate,wire⟩ := ServicePilotCutStability.extend r.wire done tail
  exact { r with candidate, wire }

theorem Reached.append (r : Reached s bs c log unread a j) (enough : 1626 ≤ bs.length)
    (tail : Bytes) : Reached s (bs ++ tail) c log (unread ++ tail) a j := by
  rw [r.wire.input, List.append_assoc]
  exact r.suffix (ServicePilotSerialSupply.no_wait r.wire enough) _

theorem Reached.bytes (r : Reached s bs c log unread a j) :
    rxBytes (front s log).moved <+: bs ∧ txBytes (front s log).moved <+: owed serial a := by
  cases ok : (front s log).success with
  | false =>
    obtain ⟨_,_,_,_,eq,_,_,balance⟩ := r.early ok
    exact ⟨⟨_, (ServicePilotCutStopped.remaining r.wire eq).symm⟩, balance.sent⟩
  | true =>
    have moved : (front s log).moved = plan log :=
      (ServicePilotWirePoll.account s 1000000 0 (plan log)).exact.mp ok
    constructor
    · rw [moved, plan, ServicePilotCutBytes.rx_ops]
      exact ⟨unread, r.wire.input.symm⟩
    · rw [(r.complete ok).2.2]
      exact List.prefix_refl _

#print axioms Reached.suffix
#print axioms Reached.append
#print axioms Reached.bytes
end FormLang.Architecture.ServicePilotPollRejected
