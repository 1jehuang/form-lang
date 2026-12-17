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

/-- Published entries, including a final refusal, address enabled accounts. -/
theorem enabled (r : BatchRun ram origin h f i n bank s u w b j y v rows out) :
    ∀ e ∈ rows.map Row.entry, e.frame.owner < 16 ∧ h.enabled.testBit e.frame.owner = true := by
  intro e he
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp he
  have mem := r.owners.2.2 _ (List.mem_map_of_mem hr)
  obtain ⟨bound, bit⟩ := List.mem_filter.mp mem
  exact ⟨List.mem_range.mp bound, Sys.KReady.Progress.maskFlag_ne.mp (bne_iff_ne.mp bit)⟩

#print axioms enabled

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
