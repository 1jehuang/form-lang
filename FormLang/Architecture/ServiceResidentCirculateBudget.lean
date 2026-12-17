import FormLang.Architecture.ServiceResidentCirculateBatch
import FormLang.Architecture.ServiceResidentCirculatePrice
import FormLang.Architecture.ServiceResidentCirculateIndex

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}

/-- Fixed 64-bit resident projection, excluding mask wait and the NEXT writer.
This bounds modeled work, not hardware time or C reachability. -/
theorem BatchRun.budget (p : BatchRun ram origin h f i count bank s u w b j y v rows out) :
    rows.length ≤ b.submitted.length ∧ b.submitted.length ≤ 16 ∧
    invoice rows out ≤ 6656521635 ∧
    Submit.price b s.reads j + invoice rows out ≤ 41216552090 := by
  have served := p.path.prefix.2
  rw [(Repeat.reorder p.loaded).2.2] at served
  have capacity : b.submitted.length ≤ 16 := by
    rw [Batch.submitted, List.length_map, ← List.length_map (f := Prod.fst),
      p.loaded.input.1.ids, Sys.KResident.owners]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have intake := p.loaded.charge.2.2.2.1
  have publication := p.path.price.2
  exact ⟨served, capacity, by omega, by omega⟩

#print axioms BatchRun.budget

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
