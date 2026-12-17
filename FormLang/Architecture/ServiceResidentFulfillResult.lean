import FormLang.Architecture.ServiceResidentFulfillSuccess

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d tail : Status} {irq : Mask.Supply} {q : List Pulse}
variable {g h : Header} {b : Batch} {s y v t : S} {i j k l m n r lo hi : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result} {p a : Port} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange}
variable {tape : Sys.KResident.Stream.Trace} {ops front rest : List Op}

/-- The final approval is reconciled with the *pre-scrub* machine at
return. Erasure is about the succeeding OUT, not the retained return
snapshot. The report certifies each forecast payment at its global index. -/
structure Receipt (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (f : Controller.Inputs)
    (st d : Status) (j : Nat) (old : Book) (visits : List Exchange)
    (w : Sys.KResident.State) (fresh : Book) (bs : List Batch)
    (tape : Sys.KResident.Stream.Trace) (actual : List Entry) (t : S) (z : Scrub.S) : Prop where
  polls : t.reads = j
  consumed : t.rx = tape.input.length
  emitted : t.sent = tape.output
  records : actual = tape.entries
  count : w.count = tape.entries.length
  slots : ∀ i, i < 16 → Admission.account Admission.bankLayout (machine t) i = (view fresh i).account
  paid : Conform.Report ram x h f st d old visits w fresh bs tape tape.entries (.exit true t z)
  erased : Roundtrip.Erased true t z

/-- No success premise. Any final run agrees with the checked prediction,
including its terminal byte positions, publication sequence and 16 balances. -/
theorem complete (boot : Startup.Run ram cpu plan x)
    (vfy : Verified g old visits w fresh bs tape)
    (all : Supply st (offered tape.input tail) irq 0 0 (schedule g bs) j)
    (run : Bootstrap.Run ram x ie st (offered tape.input tail) irq q v h b s k y f rows out xs dst)
    (fin : Final dst) : g = h ∧ ∃ t z, dst = .exit true t z ∧
      Receipt ram x h f st (offered tape.input tail) j old visits w fresh bs tape (log rows xs) t z := by
  obtain ⟨t,z,eq,bill⟩ := success boot vfy all run fin
  subst dst
  obtain ⟨same,report⟩ := Conform.report run vfy (Conform.offered_ok _ _ _)
  obtain ⟨input,actual,output,count,slots⟩ := report.stopped rfl
  have consumed := congrArg List.length input
  rw [ServiceResident.Raw.window_length] at consumed
  refine ⟨same,t,z,rfl,bill,consumed,output,actual,?_,slots,?_,report.wiped rfl⟩
  · rw [count,actual]
  · rwa [← actual]

#print axioms Receipt
#print axioms complete

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
