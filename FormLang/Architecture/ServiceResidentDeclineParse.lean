import FormLang.Architecture.ServiceResidentSubmitOpening
import FormLang.Architecture.ServiceResidentRawOversize

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- Classify the projected post-mask prefix without assuming any poll succeeds. -/
theorem parse {h : Header} {m : Nat} (nz : m ≠ 0) (fit : m < 2^16)
    (sub : m &&& h.enabled = m) (d : Status) (r : Nat) :
    (∃ b : Batch, b.Valid h h.start ∧ b.mask = m ∧ Follows d r (receive (packets b.packets))) ∨
    ∃ ps lane len, Oversize h m ps lane len ∧ Follows d r (receive (packets ps ++ putLE 2 len)) := by
  let w := ServiceResident.Raw.window d r 4320
  have split {n : Nat} {xs : Bytes} (nf : n < 2^16)
      (eq : putLE 2 m ++ w = putLE 2 n ++ xs) : m = n ∧ w = xs := by
    have a := getLE_putLE 2 m w fit
    have b := (getLE_iff (w := 2) (n := n) (rest := xs)).mpr ⟨nf, eq⟩
    exact Prod.mk.inj (Option.some.inj (a.symm.trans b))
  have prefixBytes {xs tail : Bytes} (eq : w = xs ++ tail) : Follows d r (receive xs) := by
    apply ServiceResident.Raw.follows (n := 4320) (tail := tail)
    rw [Traffic.receive_stream]
    exact eq
  rcases ServiceResident.Raw.batch (h := h) (s := h.start) (raw := putLE 2 m ++ w)
      (by change 0 + 16 < 2^64; decide) (by simp [w, putLE_length, ServiceResident.Raw.window_length]) with
    ⟨tail, eq⟩ | ⟨n, tail, nf, bad, eq⟩ | ⟨n, ps, lane, len, tail, bad, eq⟩ | ⟨b, tail, ok⟩
  · exact (nz (split (n := 0) (xs := tail) (by decide) eq).1).elim
  · obtain ⟨rfl, _⟩ := split nf eq
    exact (bad sub).elim
  · simp only [ServiceResident.Raw.body, Batch.bytes, List.append_assoc] at eq
    obtain ⟨rfl, rest⟩ := split bad.fits eq
    exact .inr ⟨ps, lane, len, bad, prefixBytes (tail := tail) (by rw [List.append_assoc]; exact rest)⟩
  · obtain ⟨valid, eq⟩ := readBatch_iff.mp ok
    rw [Batch.bytes, List.append_assoc] at eq
    obtain ⟨mask, rest⟩ := split valid.maskFits eq
    exact .inl ⟨b, valid, mask.symm, prefixBytes rest⟩

#print axioms parse
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
