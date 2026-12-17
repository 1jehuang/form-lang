import FormLang.Architecture.ServiceResidentBootstrapPredict

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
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
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}

theorem Run.frames (r : Run ram x ie st d irq q v h b s j y f rows out xs dst) :
    (rows.map Row.entry).map Entry.frame = (b.frames h.start).take rows.length ∧
    ∀ (i : Nat) e, (rows.map Row.entry)[i]? = some e → (play h.start b).entries[i]? = some e := by
  rw [r.predict, List.map_take, Sys.KResident.play_frames]
  refine ⟨rfl, ?_⟩
  intro i e atEntry
  rw [List.getElem?_take] at atEntry
  split at atEntry
  · exact atEntry
  · contradiction

theorem Run.drain (r : Run ram x ie st d irq q v h b s j y f rows out xs dst)
    {i cpu io} (ok : out = .next i cpu io) :
    rows.map Row.entry = (play h.start b).entries ∧
    io.sent = s.sent ++ (play h.start b).entries.flatMap (fun e => e.bytes h.nonce) := by
  have size := r.first.path.volume.2.1 i cpu io ok
  have full := r.first.path.prefix.1
  rw [size, List.take_length] at full
  have len : rows.length = (play h.start b).entries.length := by
    rw [size, ← List.length_map (f := Entry.frame), Sys.KResident.play_frames,
      ← List.length_map (f := Entry.frame) (as := (play h.start b).entries), Sys.KResident.play_frames]
    rfl
  have eq := r.predict
  rw [len, List.take_length] at eq
  exact ⟨eq, by rw [(r.first.output ok).1, ← full, eq]⟩

#print axioms Run.frames
#print axioms Run.drain
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
