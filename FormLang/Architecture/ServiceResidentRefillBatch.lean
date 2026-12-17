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
open Sys.KResident (State play)

/-- Reordering physical rows changes neither the live bank nor the record budget. -/
theorem Loaded.playable (p : Loaded ram origin h i count bank s u w b j y v)
    {prior : State} (cur : prior.cursor = i) (seq : prior.count = count)
    (room : count + b.submitted.length < 2^64) :
    b.Valid h prior ∧ Controller.Live ram h.nonce count bank
      ((play prior b).entries.map Entry.frame) (machine y) ∧
    (play prior b).after.count = count + b.submitted.length := by
  subst i
  have a := p.input.1
  have offer : Batch.Offer h b := ⟨⟨a.nonempty, a.maskFits⟩, a.subset, a.ids, a.sizes⟩
  have len := offer.length prior
  have ok : b.Valid h prior := ⟨a.nonempty, a.subset, a.maskFits, a.ids, a.sizes,
    by rw [seq, len]; exact room⟩
  have rows := p.rows.pending
  have ids := ok.permutation.map Sys.KServiceSession.Frame.owner
  refine ⟨ok, { p.rows with pending := ⟨fun g hg => rows.rows g (ok.permutation.mem_iff.mp hg),
    ids.nodup_iff.mpr rows.nodup, fun k hk free => rows.empty k hk (free ∘ ids.mem_iff.mpr)⟩ }, ?_⟩
  change prior.count + (b.order prior).length = _
  rw [seq, len]

#print axioms Loaded.playable

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
