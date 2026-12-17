import FormLang.Architecture.ServiceResidentRepeatBatch
import FormLang.Architecture.ServiceResidentRepeatCounter

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}

theorem Played.atIndex (p : Played ram origin h i count bank y b f r last xs control service)
    (read : Refill.Loaded ram origin h i count bank s u w b j y v) {idx : Nat} {e : Entry}
    (row : (play (snapshot i count bank) b).entries[idx]? = some e) :
    ∃ x, xs[idx]? = some x ∧ Within x e ∧ Issue.Occurrence ram f h.nonce x e ∧
      Issue.At ram f h.nonce x e := by
  have bounds := Repeat.sweep p.path.steps (by rw [read.rows.seq]; exact p.metered)
  obtain ⟨x, hx, small⟩ := bounds.atIndex row
  obtain ⟨z, hz, occ⟩ := (p.path.steps.occurrences p.keep).atIndex row
  obtain ⟨t, ht, price⟩ := p.path.steps.price.1.atIndex row
  cases Option.some.inj (hx.symm.trans hz)
  cases Option.some.inj (hx.symm.trans ht)
  exact ⟨x, hx, small, occ, price⟩

#print axioms Played.atIndex

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
