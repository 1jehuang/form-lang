import FormLang.Architecture.ServiceResidentRefillView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}

variable {z : Done.State} {ie : Bool} {irq : Mask.Supply}

/-- In the fixed 64-bit resident projection, `y` at a scrub cut is the frozen
input, not live scrub RAM. No hardware or C reachability is assumed. -/
theorem Slice.safe {left : Nat} (cut : Slice origin ie u w s j left z y) (p : Start ram origin h i count bank s) :
    Admission.Holds bank (machine y) ∧ (machine y).m.mem 0x11b400 = count ∧
    (machine y).m.mem 0x11b408 = h.nonce ∧
    ServicePilotRecurring.counter (machine y) = ServicePilotRecurring.counter (machine s) ∧
    Prologue.Saved origin (machine y) ∧ Controller.CleanStage (machine y) ∧
    Code y.base.m.mem ∧ ServiceResidentWipe.Scrub.Text (bytes (machine y)) := by
  have mem (a : Nat) (ha : Submit.Away a) : (machine y).m.mem a = (machine s).m.mem a :=
    cut.memory a ha
  refine ⟨p.live.held.transport ?_, (mem 0x11b400 (by unfold Submit.Away; omega)).trans p.live.seq,
    (mem 0x11b408 (by unfold Submit.Away; omega)).trans p.live.boot,
    mem 0x117018 (by unfold Submit.Away; omega),
    p.saved.transport ?_, ?_, p.code.keep ?_, p.wipe.move ?_⟩
  · intro a lo hi
    exact mem a (by unfold Submit.Away; omega)
  · intro a lo hi
    exact mem a (by unfold Submit.Away; omega)
  · intro a lo hi
    rw [← p.clean a lo hi, Scrub.Low.byte, Scrub.Low.byte, mem _ (by unfold Submit.Away cell; omega)]
  · intro a lo hi
    exact cut.memory a (by unfold Submit.Away; omega)
  · intro a ha
    unfold ServiceResidentWipe.Scrub.Site at ha
    exact mem a (by unfold Submit.Away; omega)

#print axioms Slice.safe

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
