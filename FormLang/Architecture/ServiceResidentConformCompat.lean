import FormLang.Architecture.ServiceResidentConformInput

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

theorem common {d i limit bs bytes} (a : Agrees d i limit bytes) (c : Chunk d i bs)
    (le : i + bs.length ≤ limit) : ∃ xs ys, bs ++ xs = bytes ++ ys := by
  have eq (k : Nat) (hb : k < bs.length) (ht : k < bytes.length) : bs[k] = bytes[k] := by
    have h := a k ht (by omega)
    rw [getElem?_pos bytes k ht] at h
    have w := congrArg (fun l : List UInt8 => l[k]?) c
    simp [ServiceResident.Raw.window, getElem?_pos, hb] at w
    exact w.symm.trans (Option.some.inj h).symm
  rcases Nat.le_total bs.length bytes.length with l | l
  · have p : List.IsPrefix bs bytes := List.prefix_iff_getElem.mpr
      ⟨l, fun k hk => eq k hk (by omega)⟩
    obtain ⟨xs, hx⟩ := p
    exact ⟨xs, [], by simpa using hx⟩
  · have p : List.IsPrefix bytes bs := List.prefix_iff_getElem.mpr
      ⟨l, fun k hk => (eq k (by omega) hk).symm⟩
    obtain ⟨ys, hy⟩ := p
    exact ⟨[], ys, by simpa using hy.symm⟩

theorem Agrees.drop {d i limit front tail} (a : Agrees d i limit (front ++ tail)) :
    Agrees d (i + front.length) limit tail := by
  intro k hk hl
  have h := a (front.length + k) (by simp [hk]) (by omega)
  simpa [List.getElem?_append_right, Nat.add_assoc] using h

theorem Agrees.weaken {d i limit bound bytes} (a : Agrees d i limit bytes)
    (le : bound ≤ limit) : Agrees d i bound bytes :=
  fun k hk hl => a k hk (Nat.lt_of_lt_of_le hl le)

#print axioms common
#print axioms Agrees.drop
#print axioms Agrees.weaken

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
