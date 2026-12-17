import FormLang.Architecture.ServiceResidentRepeatReplay
import FormLang.Architecture.ServiceResidentRepeatAudit
import FormLang.Architecture.ServiceResidentRepeatIndex

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}

theorem Replay.atIndex (p : Replay ram origin h i count bank y b f r last xs control service)
    (read : Refill.Loaded ram origin h i count bank s u w b j y v) {ix : Nat} {e : Entry}
    (row : (play (snapshot i count bank) b).entries[ix]? = some e) (lt : ix < xs.length) :
    ∃ x, xs[ix]? = some x ∧ Within x e ∧ Issue.Occurrence ram f h.nonce x e := by
  rcases p with done | stopped
  · obtain ⟨x, hx, small, occ, _⟩ := done.atIndex read row
    exact ⟨x, hx, small, occ⟩
  · apply (stopped.path.ordered stopped.keep stopped.metered).atIndex
    rw [List.getElem?_take, ite_eq_left lt, row]

#print axioms Replay.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
