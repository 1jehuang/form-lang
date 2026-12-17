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

/-- Intake preserves the current bank and cursor, independently of the parser's start state. -/
theorem intake (ok : b.Valid h h.start) (l : Controller.Live ram h.nonce count bank [] (machine s))
    (table : Scheduler.Table (machine s) (Sys.Kernel.rec i) 0) :
    Controller.Live ram h.nonce count bank b.submitted (Controller.intake (machine s) b) ∧
    Scheduler.Active (Controller.intake (machine s) b) (Sys.Kernel.rec i) b.mask ∧
    ServicePilotRecurring.counter (Controller.intake (machine s) b) = ServicePilotRecurring.counter (machine s) := by
  obtain ⟨rows, regs, mem⟩ := Intake.load ok (by change 15 < 16; decide) l.pending
  have ids := ok.permutation.map Sys.KServiceSession.Frame.owner
  have pending : Intake.Pending (Intake.receive (machine s) b) b.submitted :=
    ⟨fun f hf => rows.rows f (ok.permutation.mem_iff.mpr hf), ids.nodup_iff.mp rows.nodup,
      fun a ha free => rows.empty a ha (free ∘ ids.mem_iff.mp)⟩
  have act := Scheduler.activate_frame (Intake.receive (machine s) b) b.mask
  refine ⟨Controller.Live.transport ?_ act, Scheduler.activate_table (table.transport ?_) ok.maskFits,
    (act.keep 0x117018 (by unfold Scheduler.GP; decide)
      (by unfold Scheduler.Private; decide)).trans (mem _ (by decide))⟩
  · exact ⟨(regs RSP).trans l.sp, l.ready.transport (regs RSP) (fun a ha => mem a (by omega)),
      l.held.transport (fun a _ ha => mem a (by omega)), pending,
      (mem _ (by decide)).trans l.seq, (mem _ (by decide)).trans l.boot,
      l.fresh.transport fun a ha => mem a (by omega)⟩
  · intro a ha
    unfold Scheduler.GP at ha
    exact mem a (by omega)

#print axioms intake
end FormLang.Architecture.ServiceResidentWitnessElf.Refill
