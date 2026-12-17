import FormLang.Architecture.ServiceResidentFulfillData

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

open ServiceResident
variable {st tail : Status} {irq : Mask.Supply} {h : Header} {j : Nat}
variable {w : Sys.KResident.State} {bs : List Batch}
variable {old fresh : Book} {visits : List Exchange} {tape : Sys.KResident.Stream.Trace}
variable {ram : BootByteWalk.Bytes} {x : XSt} {ie : Bool} {q : List Pulse}
variable {g : Header} {b : Batch} {s y v : S} {k : Nat}

/-- The fixed 64-bit resident projection identifies the first reviewed batch
and leaves a reference dialogue starting from its resulting state. -/
theorem first_batch (vfy : Verified g old visits w fresh bs tape)
    (src : Source ram x ie st (offered tape.input tail) irq q v h b s k y) :
    g = h ∧ ∃ more input output es, bs = b :: more ∧
      Dialogue h (play h.start b).after input output more es w := by
  obtain ⟨eq, len, _, _, _, _, spec, same, chunk⟩ :=
    Conform.opening src vfy.run (Nat.le_refl _)
      (Conform.overlap_iff.mp (Conform.offered_ok _ _ _))
  obtain ⟨input, output, more, es, _, _, batches, _, next⟩ :=
    Conform.unpack src.opening.valid chunk (Nat.le_of_eq len.symm) spec same
  exact ⟨eq, more, input, output, es, batches, next⟩

#print axioms first_batch
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
