import FormLang.Architecture.ServiceResidentRepeatBatch
import FormLang.Architecture.ServiceResidentRepeatLimit
import FormLang.Architecture.ServiceResidentRepeatGuarded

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
/-- A serial failure is not a rejection reply. The selected packet and
its successors remain pending, and the last comparison is read-only.
The timer and the failure frame belong to this selection, not the first. -/
structure Overflow (ram : BootByteWalk.Bytes) (origin : XSt) (nonce : Nat) (bank : Bank)
    (e : Entry) (es : List Entry) (sel bad : XSt) : Prop where
  wrapped : e.number = 2^64
  live : Controller.Live ram nonce (2^64-1) bank ((e::es).map Entry.frame) sel
  clean : Controller.CleanStage sel
  words : Issue.Words sel
  guard : Packet.Trail e.frame.owner 2 (Packet.entry sel) ⟨0x11e77c,bad⟩
  regs : bad.r = sel.r
  memory : bad.m.mem = sel.m.mem
  armed : Refusal.Armed origin bad

/-- A maximal *proper* service prefix. Each hit uses the very same
publication/acknowledgement abstraction as Issue.Sweep. The final pick
executes only the owner guard and two serial instructions; there is no
logical response or new call to the guest for that frame. The control
bill starts at native entry and ends at the failure branch, before RET. -/
inductive Blocked (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs) (nonce : Nat) :
    Nat → Bank → XSt → List Call → List Entry → XSt → List XSt → Nat → Nat → Prop where
  | stop {bank x sel bad m c cs e es} :
      Scheduler.Pick x sel m c → c.owner = e.frame.owner →
      (∃ z, Gate.Accepted z sel e.frame.owner) → Overflow ram origin nonce bank e es sel bad →
      Blocked ram origin f nonce (2^64-1) bank x (c::cs) (e::es) bad [] (42+16*c.probes) 0
  | hit {n s t x sel m c cs e es y w b j bad xs a k} :
      Scheduler.Pick x sel m c → c.owner = e.frame.owner →
      Issue.At ram f nonce sel e → Issue.Settled ram f nonce n s t (es.map Entry.frame) sel e y w b j →
      Blocked ram origin f nonce (n+1) t (Controller.complete b e.frame.owner) cs es bad xs a k →
      Blocked ram origin f nonce n s x (c::cs) (e::es) bad (sel::xs)
        (23+16*c.probes+Issue.elapsed sel e+a) (j+k)

#print axioms Overflow
#print axioms Blocked

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
