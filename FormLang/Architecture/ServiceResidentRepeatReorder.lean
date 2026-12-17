import FormLang.Architecture.ServiceResidentRepeatBatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}

/-- Row order depends on the cursor, even when the sequence budget runs out. -/
theorem reorder (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    Controller.Live ram h.nonce count (Sys.KResident.bank (snapshot i count bank).accounts)
      ((play (snapshot i count bank) b).entries.map Entry.frame) (machine y) ∧
    (play (snapshot i count bank) b).after.count = count + b.submitted.length ∧
    (play (snapshot i count bank) b).entries.length = b.submitted.length := by
  have a := read.input.1
  have offer : Batch.Offer h b := ⟨⟨a.nonempty, a.maskFits⟩, a.subset, a.ids, a.sizes⟩
  have zero : b.Valid h (snapshot i 0 bank) := by
    refine ⟨a.nonempty, a.subset, a.maskFits, a.ids, a.sizes, ?_⟩
    rw [offer.length]
    have room := a.room
    rw [offer.length] at room
    exact room
  have perm : ((play (snapshot i count bank) b).entries.map Entry.frame).Perm b.submitted := by
    have p := zero.permutation
    rw [Sys.KResident.play_frames] at p ⊢
    exact p
  have rows := read.rows.pending
  have ids := perm.map Sys.KServiceSession.Frame.owner
  refine ⟨{ read.rows with
    held := fun p lt => (read.rows.held p lt).trans (account i count bank lt).symm
    pending := ⟨fun g hg => rows.rows g (perm.mem_iff.mp hg), ids.nodup_iff.mpr rows.nodup,
      fun k hk free => rows.empty k hk (free ∘ ids.mem_iff.mpr)⟩ },
    congrArg (count + ·) (offer.length (snapshot i count bank)), ?_⟩
  simpa only [List.length_map] using perm.length_eq

#print axioms reorder

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
