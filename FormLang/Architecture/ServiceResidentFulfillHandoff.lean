import FormLang.Architecture.ServiceResidentFulfillTransfer
import FormLang.Architecture.ServiceResidentFulfillBank
import FormLang.Architecture.ServiceResidentFulfillDrain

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
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d tail : Status} {irq : Mask.Supply} {q : List Pulse}
variable {g h : Header} {b : Batch} {s y v t : S} {i j k l m n r lo hi : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result} {p a : Port} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange}
variable {tape : Sys.KResident.Stream.Trace} {ops front rest : List Op}

/-- Consume one exchange while retaining absolute poll and input positions. -/
theorem batch {bal : Bank} (path : BatchRun ram x h f i n bal s st d b k y v rows out)
    (idx : i = u.cursor) (ct : n = u.count) (same : ∀ l, l < 16 → bal l = bank u.accounts l)
    (ok : b.Valid h u)
    (a : Supply st d irq v.reads v.rx (exchange h.nonce (play u b).entries ++ ops) j) :
    ∃ l cpu io, out = .next l cpu io ∧ Supply st d irq io.reads io.rx ops j := by
  obtain ⟨mid, first, last⟩ := a.split
  have chain := path.path
  rw [replay idx ct same ok] at chain
  have size : (play u b).entries.length = (b.order u).length := by
    simpa only [Batch.frames, List.length_map] using congrArg List.length (Sys.KResident.play_frames u b)
  obtain ⟨l, cpu, io, ended, reads⟩ := drain chain (by rw [ct, size]; exact ok.room) first.data first.poll
  refine ⟨l, cpu, io, ended, ?_⟩
  rw [reads, (chain.channels ended).2.1]
  rw [(Traffic.exchange_exact _ _).1, (Traffic.entries_length _ _).1] at last
  exact last

#print axioms batch
end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
