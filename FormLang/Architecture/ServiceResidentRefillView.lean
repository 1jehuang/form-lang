import FormLang.Architecture.ServiceResidentRefillEnd
import FormLang.Architecture.ServiceResidentRefillWipe
import FormLang.Architecture.ServiceResidentRefillExecute
import FormLang.Architecture.ServiceResidentRefillRate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
/-- At a scrub cut the snapshot is the frozen input. Live RAM also includes
exactly the ordered stores described by `wipe`. The packet reader and the
nine return steps emit no output and consume neither interrupts nor data
outside the two observed half-open intervals. -/
structure Slice (origin : XSt) (ie : Bool) (u w : Status) (s : S) (j left : Nat)
    (t : Done.State) (q : S) : Prop where
  seen : Notify.snapshot (Notify.post t) = some ⟨q.reads,q.rx,q.sent,machine q⟩
  status : s.reads ≤ q.reads ∧ q.reads ≤ s.reads+4320000000
  rx : s.rx ≤ q.rx ∧ q.rx ≤ s.rx+4320
  sent : q.sent = s.sent
  memory : ∀ a, Submit.Away a → q.base.m.mem a = s.base.m.mem a
  wipe : Renew.cleanup left (Notify.post t)
  replay : ∀ (u' w' : Status) (g : Mask.Supply),
    (∀ a, s.reads ≤ a → a < q.reads → u' a = u a) → (∀ a, s.rx ≤ a → a < q.rx → w' a = w a) →
    Relay.cpu origin ie u' w' g j (.active s) = some t

#print axioms Slice

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
