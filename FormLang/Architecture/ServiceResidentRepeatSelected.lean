import FormLang.Architecture.ServiceResidentRepeatPartial
import FormLang.Architecture.ServiceResidentRepeatMask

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

theorem issued {ram f nonce last x cs es z xs ops a k c tail m}
    (p : Issue.Sweep ram f nonce last x cs es z xs ops a k) (hits : cs = c::tail)
    (sp : x.r RSP = 0x11af90) (active : x.r 13 = m) :
    ∃ e sel, es.head? = some e ∧ xs.head? = some sel ∧ Scheduler.Pick x sel m c ∧
      c.owner = e.frame.owner ∧ Issue.At ram f nonce sel e := by
  subst cs
  cases p with
  | hit _ pick owner _ issuedAt _ _ =>
    rw [← active, mask pick sp]
    exact ⟨_, _, rfl, rfl, pick, owner, issuedAt⟩

#print axioms issued

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
