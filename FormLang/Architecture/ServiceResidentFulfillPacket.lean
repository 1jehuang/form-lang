import FormLang.Architecture.ServiceResidentFulfillTransfer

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

variable {st d : Status} {irq : Mask.Supply} {j : Nat} {ops : List Op}
variable {h : Header} {b : Batch} {s : S} {u : Sys.KResident.State}

theorem packet (ok : b.Valid h u) (bp : s.bp = b.mask)
    (a : Supply st d irq s.reads s.rx (receive (Submit.packets b.packets) ++ ops) j) :
    ∃ k, Submit.ReadyRows h s.bp st d s.reads s.rx k b ∧
      Supply st d irq k (s.rx + (Submit.packets b.packets).length) ops j := by
  obtain ⟨k, payload, tail⟩ := a.split
  rw [Traffic.receive_stream] at tail
  refine ⟨k, ⟨{ok with room := ?_}, bp.symm, payload.poll, payload.data⟩, tail⟩
  have len := ((Sys.KReady.Progress.maskOrder_perm h.start.cursor b.mask).trans
    (Sys.KReady.Progress.maskOrder_perm u.cursor b.mask).symm).length_eq
  change (b.order h.start).length = (b.order u).length at len
  change 0 + (b.order h.start).length < 2^64
  rw [Nat.zero_add, len]
  exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) ok.room

#print axioms packet

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
