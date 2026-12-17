import FormLang.Architecture.ServiceResidentRoundtripTurn
import FormLang.Architecture.ServiceResidentRoundtripDrained
import FormLang.Architecture.ServiceResidentRoundtripWrite
import FormLang.Architecture.ServiceResidentRoundtripBranch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}

theorem arrive (r : BatchRun ram origin h f p.index p.count p.bank s u w b j y v rows out) :
    ∃ dst, Arrive ram origin h p rows out dst := by
  cases out with
  | next i cpu io =>
    obtain ⟨_, hist, ready⟩ := drained r rfl
    exact ⟨_,.drained hist ready⟩
  | full => exact ⟨_,.exhausted⟩
  | refused last =>
    obtain ⟨_,_,rfl,_⟩ := r.path.ending.2
    exact ⟨_,.refused⟩

/-- Every actual, nonempty selection after NEXT is a valid live intake
boundary, without a timer reset or a fresh account image. -/
theorem Admit.start (a : Admit origin u w irq p k m s) (r : Ready ram origin h p) :
    Refill.Start ram origin h p.index p.count p.bank s ∧
      Credit (machine s) p.count ∧ counter (machine s) = counter p.cpu := by
  cases a with
  | search sent pick nz =>
    cases sent with
    | sent ok =>
      obtain ⟨reader,timer⟩ := r.sent ok
      obtain ⟨cr,eq⟩ := kept reader.credit pick.mask.path.keep
      exact ⟨reader.search pick nz, cr, eq.trans timer⟩

#print axioms arrive
#print axioms Admit.start

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
