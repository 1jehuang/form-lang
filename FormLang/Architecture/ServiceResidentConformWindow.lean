import FormLang.Architecture.ServiceResidentConformCheck

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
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

theorem window_iff {d i limit input} : Agrees d i limit input ↔
    ServiceResident.Raw.window d i (min input.length (limit-i)) = input.take (limit-i) := by
  unfold ServiceResident.Raw.window
  constructor
  · intro h
    apply List.ext_getElem
    · simp [Nat.min_comm]
    intro k hk _
    simp only [List.length_map, List.length_range] at hk
    have hl : k < input.length := by omega
    have e := h k hl (by omega)
    rw [List.getElem?_eq_getElem hl, Option.some.injEq] at e
    simpa using e.symm
  · intro h k hk hl
    have bound : k < min input.length (limit-i) := by omega
    have e := congrArg (fun xs : List UInt8 => xs[k]?) h
    have lt : k < limit-i := by omega
    simpa [List.getElem?_take, lt, List.getElem?_range, bound] using e.symm

theorem exact_input {d input t} (h : Agrees d 0 t input) (n : t = input.length) :
    ServiceResident.Raw.window d 0 t = input := by
  simpa [n] using window_iff.mp h

theorem independent {d d' i limit input} (eq : ∀ j, i ≤ j → j < limit → d j = d' j) :
    overlap d i limit input = overlap d' i limit input := by
  rw [Bool.eq_iff_iff, overlap_iff, overlap_iff]
  constructor <;> intro h k hk hl
  · rw [← eq _ (by omega) hl]
    exact h k hk hl
  · rw [eq _ (by omega) hl]
    exact h k hk hl

#print axioms window_iff
#print axioms exact_input
#print axioms independent

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
