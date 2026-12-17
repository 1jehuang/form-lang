import FormLang.Architecture.ServiceResidentFulfillSupply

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
/-- A matching sequence of response polls and ACKs rules out the last
wire refusal. Only the serial room of this batch is needed. -/
theorem drain {bal : Bank} {first : Bool} {z : XSt} {io : Repeat.Channels}
    (path : Chain ram x h f st d n bal es first z io rows out)
    (room : n + es.length < 2^64)
    (wire : Follows d io.rx (exchange h.nonce es))
    (poll : Walk st io.reads (exchange h.nonce es) j true (exchange h.nonce es)) :
    ∃ i y dst, out = .next i y dst ∧ dst.reads = j := by
  induction path with
  | done => cases poll; exact ⟨_, _, _, rfl, rfl⟩
  | full => rw [List.length_cons] at room; omega
  | refused attempt erased =>
    obtain ⟨u, ack⟩ := attempt.accepted wire poll
    obtain ⟨_, _, final, _⟩ := erased
    cases ack.symm.trans final
  | more attempt _ ih =>
    obtain ⟨data, pre, step⟩ := attempt.walk rfl
    obtain ⟨wire', poll'⟩ := (Circulate.divide pre data).mp ⟨wire, poll⟩
    rw [List.length_cons] at room
    apply ih (by omega) _ poll'
    simp only [Circulate.after, step]
    exact wire'

#print axioms drain

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
