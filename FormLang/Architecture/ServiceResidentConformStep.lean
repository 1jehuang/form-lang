import FormLang.Architecture.ServiceResidentConformSelect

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

private theorem size (u : Sys.KResident.State) (b : Batch) :
    (play u b).entries.length = (b.order u).length := by
  simpa only [Batch.frames, List.length_map] using congrArg List.length (Sys.KResident.play_frames u b)

/-- A drained batch advances the cursor, serial and received byte count together. -/
theorem advance {ram x h f i n a s st d b j y v rows out}
    (r : Circulate.BatchRun ram x h f i n a s st d b j y v rows out)
    {u : Sys.KResident.State} (idx : i = u.cursor) (ct : n = u.count)
    {l z io} (e : out = .next l z io) :
    l = (play u b).after.cursor ∧ n + rows.length = (play u b).after.count ∧
    io.rx = v.rx + ((play u b).acks h.nonce).length := by
  subst i n
  have len := r.path.volume.2.1 _ _ _ e
  rw [size] at len
  change rows.length = (b.order u).length at len
  refine ⟨?_, congrArg (u.count + ·) len, ?_⟩
  · have ring := r.loaded.active
    have cur := landed r.path (i := u.cursor) (by rw [ring.mask]; exact ring) e
    rw [r.owners.1, len, Batch.order, List.take_length] at cur
    exact cur
  · have received := (r.path.channels e).2.1
    rw [size] at received
    have ack (q : Entry) := (q.length h.nonce).1
    simp only [Sys.KResident.Turn.acks, List.length_flatMap, ack, List.map_const',
      List.sum_replicate_nat, size]
    rw [Nat.mul_comm]
    exact received

#print axioms advance
end FormLang.Architecture.ServiceResidentWitnessElf.Conform
