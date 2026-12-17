import FormLang.Architecture.ServiceResidentExpirationShutdown
import FormLang.Architecture.ServiceResidentExpirationReady
import FormLang.Architecture.ServiceResidentExpirationProtected
import FormLang.Architecture.ServiceResidentExpirationDebit
import FormLang.Architecture.ServiceResidentExpirationText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed start events elapsed)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {irr : Nat → Bool} {stop : XSt}
variable {f : Controller.Inputs} {nonce : Nat} {item : Entry} {rep : Resume.Report} {result : XSt}
variable {before : List ServiceResidentBus.Pulse} {replies : List Hardware.ServiceDma.Reply}
variable {job : Visit ram (f i) q rep.target.cpu out n u z next o v w}

/-- This alternative uses the original attempt's charged CPU and payer;
no private input, ACK, or software return is requested on the fault path. -/
theorem shutdown (act : Resume.Work ram f nonce i x item rep)
    (jump : Resume.Jump ram (f i) x item rep q out result n)
    (txt : ServiceResidentWipe.Scrub.Text (bytes x))
    (obs : Observed (rep := rep) before replies job)
    (cut : Cut job a ls rs) (hit : Fired job a irr stop) :
    Shutdown ram before replies nonce item rep stop := by
  have hi := act.settled.issue.parsed.row.owner
  have paid := debit act jump
  obtain ⟨held,ext,restore⟩ := hit.preserve hi paid
  obtain ⟨_,_,_,_,_,_,_,fail⟩ := hit.prior
  obtain ⟨code,cert⟩ := linked job fail (staged act jump txt)
  have seen := outside cut obs ext
  have raw := seen.also restore.byte
  exact ⟨paid,held,hit.restored hi paid,seen,code,cert,raw.exterior,raw.replies⟩

#print axioms shutdown

end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
