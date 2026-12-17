import FormLang.Architecture.ServiceResidentConformCompat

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

theorem stopped {ram x h f st d irq p rows k m dst} (r : Turn ram x h f st d irq p rows k m dst)
    {t z} (e : dst = .exit true t z) {u input output bs es w}
    (spec : Dialogue h u input output bs es w) (same : Agrees d p.io.rx (rx dst) input) :
    input = [0,0] ∧ es = [] ∧ bs = [] := by
  obtain ⟨_, _, consumed, zero, _⟩ := r.success e
  change (d p.io.rx).toNat + 256 * (d (p.io.rx + 1)).toNat = 0 at zero
  have chunk : Chunk d p.io.rx [0,0] := by
    change [d p.io.rx, d (p.io.rx + 1)] = [0,0]
    have lo : d p.io.rx = 0 := by apply UInt8.toNat_inj.mp; change _ = (0 : Nat); omega
    have hi : d (p.io.rx + 1) = 0 := by apply UInt8.toNat_inj.mp; change _ = (0 : Nat); omega
    rw [lo, hi]
  rw [e, rx, consumed] at same
  obtain ⟨xs, ys, eq⟩ := common same chunk (Nat.le_refl _)
  cases spec with
  | stop => exact ⟨rfl, rfl, rfl⟩
  | @turn s b tail out rounds entries last ok more =>
    rw [List.append_assoc, List.append_assoc] at eq
    have parsed := readBatch_iff.mpr ⟨ok, eq⟩
    have reject : readBatch h u ([0,0] ++ xs) = none := by rfl
    rw [reject] at parsed
    contradiction

#print axioms stopped

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
