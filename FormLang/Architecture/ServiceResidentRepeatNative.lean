import FormLang.Architecture.ServiceResidentRefill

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
variable {c : Call} {selected : XSt}

/-- The intake already paid for the two argument loads and CALL. -/
theorem native (read : Refill.Loaded ram origin h i count bank s u w b j y v)
    (pick : Scheduler.Pick (machine y) selected b.mask c) :
    Submit.translated (machine y) (machine v) = Scheduler.enter .probe (machine y) ∧
    Advance.Route (40+16*c.probes) (.native 0 (Submit.translated (machine y) (machine v)))
      (.gate ⟨0x11e5ad,selected⟩) := by
  have entry : Submit.translated (machine y) (machine v) = Scheduler.enter .probe (machine y) := by
    obtain ⟨core, ax, dx, z, f, sp, rfl, rfl⟩ := read.scan.link
    exact (Submit.native sp pick).1
  refine ⟨entry, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, code, _⟩ := read.start.keep read.scan.front
  obtain ⟨_, r, run, ra, g, idx, post, text, map, trail⟩ :=
    Gate.returned (x := machine y) (Issue.guard code) read.rows.sp pick
  have ok : Gate.Accepted (exec1 .ret r) selected c.owner := ⟨text,map,g,idx,post,trail⟩
  have span : Advance.Span (22+16*c.probes+1) (.native 0 (Scheduler.enter .probe (machine y)))
      (.gate (Gate.entry (exec1 .ret r))) :=
    Advance.called (site := .probe) read.rows.sp read.active.toTable run ra
  rw [entry, show 40+16*c.probes = 22+16*c.probes+1+17 by omega]
  exact span.thenRoute (Advance.guard_path ok)

#print axioms native

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
