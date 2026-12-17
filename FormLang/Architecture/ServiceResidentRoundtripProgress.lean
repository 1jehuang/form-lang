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

/-- Publication progress in the fixed 64-bit resident projection. -/
theorem progress {idx cpu dst} (r : BatchRun ram origin h f i n bank s u w b j y v rows out)
    (endAt : out = .next idx cpu dst) :
    1 ≤ rows.length ∧ rows.length ≤ 16 ∧ n + rows.length < 2^64 := by
  obtain ⟨fit, complete, _⟩ := r.path.volume
  obtain ⟨served, capacity, _⟩ := r.budget
  refine ⟨?_, Nat.le_trans served capacity, fit⟩
  rw [complete idx cpu dst endAt]
  apply List.length_pos_iff.mpr
  intro empty
  obtain ⟨cs,last,drain,_⟩ := Sys.KReady.Progress.seed_drain r.loaded.start.cursor (maskFlag b.mask)
  have order := (drain_play (s := Repeat.snapshot i n bank) (b := b) r.loaded.start.cursor drain).2.2.1
  obtain ⟨c,rest,eq,_⟩ := Repeat.head (r := ⟨cs,last⟩) r.loaded drain
  change cs = c::rest at eq
  rw [empty,eq] at order
  contradiction

#print axioms progress

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
