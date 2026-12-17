import FormLang.Architecture.ServiceResidentCirculateBatch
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

theorem BatchRun.owners (p : BatchRun ram origin h f i count bank s u w b j y v rows out) :
    let ids := rows.map (fun r => r.entry.frame.owner)
    ids = (Sys.KReady.Progress.maskOrder i b.mask).take rows.length ∧ ids.Nodup ∧
      ∀ q ∈ ids, q ∈ Sys.KResident.owners h.enabled := by
  have eq : rows.map (fun r => r.entry.frame.owner) =
      (Sys.KReady.Progress.maskOrder i b.mask).take rows.length := by
    change List.map ((Frame.owner ∘ Entry.frame) ∘ Row.entry) rows = _
    rw [← List.map_map, p.path.prefix.1, List.map_take, ← List.map_map,
      Sys.KResident.play_frames, Batch.frames, List.map_map]
    exact congrArg (List.take rows.length) (List.map_id _)
  dsimp only
  rw [eq]
  have cursor := p.loaded.start.cursor
  refine ⟨rfl, (Sys.KReady.Progress.order_nodup cursor (maskFlag b.mask)).sublist
    (List.take_sublist _ _), ?_⟩
  intro q hq
  obtain ⟨bound, bit⟩ := (Sys.KReady.Progress.maskOrder_mem cursor).mp (List.mem_of_mem_take hq)
  have enabled := congrArg (fun m => m.testBit q) p.loaded.input.1.subset
  simp [Nat.testBit_and, bit] at enabled
  exact List.mem_filter.mpr ⟨List.mem_range.mpr bound,
    bne_iff_ne.mpr (Sys.KReady.Progress.maskFlag_ne.mpr enabled)⟩

#print axioms BatchRun.owners

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
