import FormLang.Architecture.ServiceResidentRoundtripPort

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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}

/-- In the fixed 64-bit projection, the nonzero NEXT mask starts search
with the retained bank, cursor and serial. -/
theorem Waiting.search (r : Waiting ram origin h p s) (a : Done.Choice u w irq s lo t)
    (nz : Mask.pair w s ≠ 0) : Refill.Start ram origin h p.index p.count p.bank t := by
  obtain ⟨pc,cx,bx,port,bp,mask,sp⟩ := Permit.ports r.ready.start a nz
  have keep := a.mask.path.keep
  obtain ⟨live,ring,clean⟩ := Renew.remains r.live r.table r.clean keep sp
  refine ⟨live,ring,r.index,clean,Permit.saved r.ready a,?_,?_,Permit.text r.ready a,
    pc,cx,bx,port,a.branch.r15.trans r.enabled,by rw [bp]; exact nz,
    by rw [bp]; exact Mask.small _ _,by rw [bp, ← r.enabled]; exact a.branch.subset,
    mask.trans bp.symm⟩
  · apply ServiceResidentWipe.Scrub.Text.move r.ready.armed.text
    intro addr site
    unfold ServiceResidentWipe.Scrub.Site at site
    exact keep addr (by unfold Mask.Away; omega)
  · apply r.ready.armed.code.keep
    intro addr lo hi
    exact keep addr (by unfold Mask.Away; omega)

#print axioms Waiting.search

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
