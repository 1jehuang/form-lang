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
open ServiceResident.Raw (window)
open Sys.KResident (putLE)

private theorem splitWindow (d : Status) (i n m : Nat) :
    window d i (n+m) = window d i n ++ window d (i+n) m := by
  simp only [window, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc]

private theorem encodePair (a b : UInt8) : putLE 2 (Mask.word a b) = [a,b] := by
  simp only [putLE, Mask.word, List.cons.injEq, ← UInt8.toNat_inj, UInt8.toNat_ofNat']
  have := a.toNat_lt
  have hb := b.toNat_lt
  exact ⟨by omega, by omega, trivial⟩

theorem received {ram x h st d irq p k m s b j y v}
    (a : Roundtrip.Admit x st d irq p k m s)
    (r : Refill.Loaded ram x h p.index p.count p.bank s st d b j y v) :
    v.rx = p.io.rx + b.bytes.length ∧ Chunk d p.io.rx b.bytes := by
  cases a with
  | search sent pick _ =>
    cases sent with
    | sent out =>
      have mask := r.input.2.1
      rw [pick.branch.bp, Mask.pair, out.rx] at mask
      have payload := r.input.2.2.2
      simp [ServiceResident.Raw.Follows, Traffic.receive_stream, pick.branch.count,
        out.rx] at payload
      unfold Chunk
      rw [r.scan.reads.2.1, pick.branch.count, out.rx, Batch.bytes, mask, encodePair,
        List.length_append, ← Nat.add_assoc, splitWindow]
      change _ ∧ _ ++ window d (p.io.rx + 2) (Submit.packets b.packets).length = _
      rw [← payload]
      exact ⟨rfl, rfl⟩

#print axioms received
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
