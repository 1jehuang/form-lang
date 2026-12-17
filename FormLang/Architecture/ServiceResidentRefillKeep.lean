import FormLang.Architecture.ServiceResidentRefillDefs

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

/-- Every permitted projected prefix preserves these facts, even across CALL. -/
theorem Start.keep (p : Start ram origin h i count bank s) (path : Submit.Trail u w k s y) :
    Admission.Holds bank (machine y) ∧ (machine y).m.mem 0x11b400 = count ∧
    (machine y).m.mem 0x11b408 = h.nonce ∧
    ServicePilotRecurring.counter (machine y) = ServicePilotRecurring.counter (machine s) ∧
    y.r15 = h.enabled ∧ Prologue.Saved origin (machine y) ∧ Controller.CleanStage (machine y) ∧
    Code y.base.m.mem ∧ ServiceResidentWipe.Scrub.Text (bytes (machine y)) := by
  have mem (a : Nat) (ha : Submit.Away a) : (machine y).m.mem a = (machine s).m.mem a :=
    path.keep a ha
  refine ⟨p.live.held.transport ?_, (mem 0x11b400 (by unfold Submit.Away; omega)).trans p.live.seq,
    (mem 0x11b408 (by unfold Submit.Away; omega)).trans p.live.boot,
    mem 0x117018 (by unfold Submit.Away; omega), (Permit.submitted path).trans p.enabled,
    p.saved.transport ?_, ?_, p.code.keep ?_, p.wipe.move ?_⟩
  · intro a lo hi
    exact mem a (by unfold Submit.Away; omega)
  · intro a lo hi
    exact mem a (by unfold Submit.Away; omega)
  · intro a lo hi
    rw [← p.clean a lo hi, Scrub.Low.byte, Scrub.Low.byte, mem _ (by unfold Submit.Away cell; omega)]
  · intro a lo hi
    exact path.keep a (by unfold Submit.Away; omega)
  · intro a ha
    unfold ServiceResidentWipe.Scrub.Site at ha
    exact mem a (by unfold Submit.Away; omega)

#print axioms Start.keep

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
