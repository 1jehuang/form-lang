import FormLang.Architecture.ServiceResidentInactive
import FormLang.Architecture.ServiceResidentPortBound
import FormLang.Sys.KResidentReservation
import FormLang.Sys.KResidentStream

/-!
# The resident service contract

A normal accepted capture, a single fixed image, arbitrary initial RAM,
registers, probe inputs and per-request scratch and IRQ0 plans. The physical controller projection and
its counted native slices share the SAME states, not separate executions
of a scheduler, a debit example and an interpreter. The host projection
has the same initial/final balances but can reserve in any per-batch order.

This is a realization of the completed serial protocol. Header and packet
intake, fixed-form controller effects, serial transfers, warm-cache setup
and terminal entry are projections. It does not derive C execution, actual
I/O, firmware, delivery fairness, crash atomicity or timing from an ELF file.
See docs/RESIDENT.md for the precise trust and failure boundaries.
-/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs Drained start)
open Sys.KReady.Progress (Round Rounds probes Agreement)
open Sys.Kernel (rec)
open ServicePilotRecurring (counter)
open ServicePilotProbeBoot (Plan)
open ServiceResidentCalls (work)

variable {ram : BootByteWalk.Bytes} {x y : XSt} {f : Inputs} {input output : Bytes}
  {h : Header} {bs : List Batch} {es : List Entry} {u : State} {rs : List Round} {k : Nat}

structure Execution (ram : BootByteWalk.Bytes) (x : XSt) (f : Inputs)
    (input output : Bytes) (h : Header) (bs : List Batch) (es : List Entry) (u : State)
    (rs : List Round) (y : XSt) (k : Nat) : Prop where
  armed : Startup.Armed ram x
  wire : Session input output h bs es u
  predictor : Stream.predict? h.bytes (bs.map Batch.bytes) [0,0] = some ⟨input,output,es,u⟩
  traffic : Traffic.Ordered (Traffic.schedule h bs) input output bs.length
  booted : Controller.Live ram h.nonce 0 (bank h.accounts) [] (start x h)
  ring : Scheduler.Table (start x h) (rec 15) 0
  rounds : Rounds (rec 15) (bs.map Batch.mask) rs (rec u.cursor)
  agreement : Agreement bs es u rs (rec u.cursor)
  run : Drained ram f h h.start (start x h) bs rs es u y k
  invoked : counter y = (es.filterMap work).length
  numbered : y.m.mem 0x11b400 = es.length
  indexed : (rs.flatMap Round.calls).length = es.length + bs.length
  scheduler : Scheduler.cost (rs.flatMap Round.calls) =
    22*(es.length + bs.length) + 16*(probes (rs.flatMap Round.hits) + 16*bs.length)
  maximum : Scheduler.cost (rs.flatMap Round.calls) ≤ 886*bs.length
  service : k ≤ 100*(es.map Entry.charge).sum + 4217*counter y

/-- Collect the interface and resource guarantees without choosing a
particular scheduler history or replaying the incoming machine. -/
theorem assemble (armed : Startup.Armed ram x) (wire : Session input output h bs es u)
    (tr : Rounds (rec 15) (bs.map Batch.mask) rs (rec u.cursor))
    (run : Drained ram f h h.start (start x h) bs rs es u y k) :
    Execution ram x f input output h bs es u rs y k := by
  have predictor : Stream.predict? h.bytes (bs.map Batch.bytes) [0,0] = some ⟨input,output,es,u⟩ :=
    Stream.predict?_iff.mpr ⟨h,bs,rfl,rfl,rfl,wire⟩
  have a := Sys.KReady.Progress.session_matches wire tr
  obtain ⟨price,limit⟩ := Scheduler.costs wire tr
  have number := wire.numbers.1
  rw [number] at price
  have valid : Header.Valid h := by cases wire with | run v _ => exact v
  obtain ⟨live,table,zero⟩ := Controller.boot valid armed
  have count := run.measure.count
  rw [zero,Nat.zero_add] at count
  refine ⟨armed,wire,predictor,Traffic.ordered wire,live,table,tr,a,run,count,
    run.live.seq.trans number,by rw [a.calls,number],price,limit,?_⟩
  rw [count]; exact run.measure.ticks

/-- No hardware execution or successful scheduler outcome is required as
an input. Even the final miss at every NEXT is constructed. -/
theorem execute (wire : Session input output h bs es u) (ram : BootByteWalk.Bytes)
    (initial : XSt) (p : Plan) (f : Inputs) :
    ∃ x rs y k, Startup.Run ram initial p x ∧ Execution ram x f input output h bs es u rs y k := by
  obtain ⟨x,boot⟩ := Startup.boot ram initial p
  obtain ⟨_,cur,legal⟩ := Sys.KReady.Progress.session_order wire
  obtain ⟨rs,tr,_⟩ := Sys.KReady.Progress.rounds_exist (show 15 < 16 by decide) legal
  rw [← cur] at tr
  have pack (y : XSt) (k : Nat) := assemble (f := f) (y := y) (k := k) boot.armed wire tr
  cases wire with
  | run valid d =>
    obtain ⟨live,table,zero⟩ := Controller.boot valid boot.armed
    obtain ⟨y,k,run⟩ := Controller.loop d (by change 15 < 16; decide) live table (by rw [zero]; exact Nat.zero_le _) tr f
    exact ⟨x,rs,y,k,boot,pack y k run⟩

theorem realize (ram : BootByteWalk.Bytes) (initial : XSt) (p : Plan) (f : Inputs) :
    oracle input = some output ↔
      ∃ h bs es u x rs y k, Startup.Run ram initial p x ∧ Execution ram x f input output h bs es u rs y k := by
  constructor
  · intro ok
    obtain ⟨h,bs,es,u,wire⟩ := oracle_iff.mp ok
    exact ⟨h,bs,es,u,execute wire ram initial p f⟩
  · rintro ⟨h,bs,es,u,_,_,_,_,_,run⟩; exact oracle_iff.mpr ⟨h,bs,es,u,run.wire⟩

/-- Attainability on genuine session traces, not just on an isolated mask
or a sum of unrelated per-invocation maxima. Excludes RET and all caller work. -/
theorem sharp (n : Nat) (room : 16*n < 2^64) (ram : BootByteWalk.Bytes)
    (initial : XSt) (p : Plan) (f : Inputs) :
    ∃ input output h bs es u x rs y k, Startup.Run ram initial p x ∧
      Execution ram x f input output h bs es u rs y k ∧
      bs.length = n ∧ Scheduler.cost (rs.flatMap Round.calls) = 886*n := by
  obtain ⟨i,o,h,b,e,u,s,len,exactCost⟩ := Scheduler.sharp n room
  obtain ⟨x,rs,y,k,boot,run⟩ := execute s ram initial p f
  exact ⟨_,_,_,_,_,_,_,_,_,_,boot,run,len,exactCost _ _ run.rounds⟩

namespace Execution

/-- No controller turn resurrects the disabled second physical token. The
private arena is zero even on the empty session and after any final skip. -/
theorem quiescent (a : Execution ram x f input output h bs es u rs y k) :
    y.m.mem 0x113000 = 0 ∧ ServicePilotReentry.Zero y :=
  ⟨a.run.steps.idle a.booted.fresh.idle, a.run.live.fresh.clean⟩

/-- Debit and epoch conservation in the actual two-word bank, including
charges for invalid code and zero-fuel cancellation. -/
theorem balances (a : Execution ram x f input output h bs es u rs y k) {i : Nat} (hi : i < 16) :
    let read := fun w => Admission.account Admission.bankLayout w i
    (read y).fuel + ((owned i es).map Entry.charge).sum = (read (start x h)).fuel ∧
    (read y).epoch = (read (start x h)).epoch +
      ((owned i es).map fun e => Sys.KServiceLedger.tickets e.response).sum := by
  dsimp only
  rw [a.run.live.held _ hi,a.booted.held _ hi]
  exact a.wire.history.accounting i

/-- Other rows, other owners' requests, grouping, nonces, initial RAM and
scratch may differ. The observation deliberately excludes global sequence
numbers, interleaving, service times, physical side channels and faults. -/
theorem owner {ram' x' f' input' output' h' bs' es' u' rs' y' k' i}
    (a : Execution ram x f input output h bs es u rs y k)
    (b : Execution ram' x' f' input' output' h' bs' es' u' rs' y' k') (hi : i < 16)
    (initial : Admission.account Admission.bankLayout (start x h) i =
      Admission.account Admission.bankLayout (start x' h') i)
    (same : (bs.flatMap Batch.submitted).filter (fun p => i == p.owner) =
      (bs'.flatMap Batch.submitted).filter (fun p => i == p.owner)) :
    observation i es (Admission.account Admission.bankLayout y) =
      observation i es' (Admission.account Admission.bankLayout y') := by
  rw [a.booted.held _ hi,b.booted.held _ hi] at initial
  unfold observation
  rw [a.run.live.held _ hi,b.run.live.held _ hi]
  exact a.wire.owner_view b.wire initial same

open Sys.KServiceRecovery (Nonrollback initial reply)

/-- For each choice of host reservation order and external reply loss, a
settled realization with the same balances on every provisionable slot.
The independent anchor and authenticated single-writer premises live in
the reservation model. No operation on an actual database is assumed to
be verified by this result. -/
theorem prepayment (a : Execution ram x f input output h bs es u rs y k)
    {orders} (p : Reservation.Orders bs orders) (sent : Entry → Bool) :
    ∃ log, Reservation.Rounds sent h.start bs orders es u log ∧
      Sys.KServiceRecovery.Run (initial (bank h.accounts)) log (initial (bank u.accounts)) ∧
      log.filterMap reply = es.filterMap (Reservation.visible sent) ∧
      (∀ i, Nonrollback i log) ∧ ∀ i, i < 16 →
        Admission.account Admission.bankLayout (start x h) i = bank h.accounts i ∧
        Admission.account Admission.bankLayout y i = bank u.accounts i := by
  obtain ⟨log,r,m,v,n⟩ := a.wire.reservations p sent
  exact ⟨log,r,m,v,n,fun i hi => ⟨a.booted.held i hi,a.run.live.held i hi⟩⟩

open Traffic (schedule)
open Traffic.Port (Competes data lsr projection)

/-- Compulsory operations with the wire fixed and a fresh status sample
for each byte. Neither this nor the conditional upper bound counts cycles. -/
theorem ports (a : Execution ram x f input output h bs es u rs y k) :
    Traffic.Invoice input output h bs es u ∧
    (∀ t, Competes input output t → 2*(input.length+output.length) ≤ data t + lsr t) ∧
    Competes input output (projection (schedule h bs)) ∧
    data (projection (schedule h bs)) + lsr (projection (schedule h bs)) =
      2*(input.length+output.length) ∧
    ∀ status B D j, B ≤ 1000000 → Traffic.Supply status B D 0 (schedule h bs) j →
      Traffic.Completion status B D j h bs input output := by
  obtain ⟨bill,low,_,attain,d,l⟩ := Traffic.port_minimum a.wire
  refine ⟨bill,fun t ok => ?_,attain,by omega,fun _ _ _ _ => Traffic.session_progress a.wire⟩
  obtain ⟨first,second,_⟩ := low t ok
  omega

end Execution

#print axioms realize
#print axioms sharp
#print axioms Execution.owner
#print axioms Execution.prepayment
#print axioms Execution.ports
end FormLang.Architecture.ServiceResident
