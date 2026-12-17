import FormLang.Architecture.ServiceResidentRoundtripArrive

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

theorem Admit.continue (a : Admit origin u w irq p k m s) (r : Ready ram origin h p)
    (f : Controller.Inputs) : ∃ rows n dst, Turn ram origin h f u w irq p rows n m dst := by
  obtain ⟨reader,cr,_⟩ := a.start r
  obtain ⟨_,_,result⟩ := reader.total u w
  cases result with
  | abort start bad => exact ⟨_,_,_,.declined a (.abort start bad)⟩
  | probe read =>
    obtain ⟨rows,out,run⟩ := Circulate.batch cr read f
    obtain ⟨_,stop⟩ := arrive (p := p) run
    exact ⟨_,_,_,.served a run stop⟩

/-- Classify every actual writer and reader tape, including malformed
packets, full counters, missing interrupts and infinite clean waits. -/
theorem total (r : Ready ram origin h p) (f : Controller.Inputs) (u w : Status)
    (irq : Mask.Supply) : ∃ rows k m dst, Turn ram origin h f u w irq p rows k m dst := by
  obtain ⟨_,_,path⟩ := r.writer.finish u w p.io.reads p.io.rx p.io.sent
  cases path with
  | refused bad recov => exact ⟨_,_,_,_,.broken (.refused bad recov)⟩
  | sent ok =>
    have wait := (r.sent ok).1
    rcases wait.ready.total u w irq with idle | ⟨_,_,parked⟩ | ⟨_,_,d⟩
    · exact ⟨_,_,_,_,.quiet (.sent ok) idle⟩
    · exact ⟨_,_,_,_,.parked (.sent ok) parked⟩
    cases d with
    | refused reason bound result =>
      exact ⟨_,_,_,_,.stop (.sent ok) (.refused reason bound result) result.pc⟩
    | stop pick walk result mem =>
      exact ⟨_,_,_,_,.stop (.sent ok) (.stop pick walk result mem) result.pc⟩
    | search pick nz _ =>
      obtain ⟨_,_,_,turn⟩ := Admit.continue (.search (.sent ok) pick nz) r f
      exact ⟨_,_,_,_,turn⟩

#print axioms Admit.continue
#print axioms total

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
