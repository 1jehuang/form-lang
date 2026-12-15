import FormLang.Architecture.ServiceResidentOnline
import FormLang.Architecture.ServiceResidentPrice
import FormLang.Architecture.ServiceResidentExit
import FormLang.Architecture.ServiceResidentPeak
import FormLang.Sys.KResidentWindow

/-!
# Progress and joint operating envelope of the resident service

Each offered record has its own concrete publication cut within the batch,
including refusals. The instruction envelope sums only the counted slices
of the selected path. Port polls have their own metric and require supply.
Neither metric bounds scheduler wait before submission or elapsed time.
-/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs start publish)
open Sys.KReady.Progress (Round)
open ServicePilotRecurring (counter)
open ServiceResidentCalls (work)
open Sys.KServiceSession (Frame)

variable {ram : BootByteWalk.Bytes} {x y : XSt} {f : Inputs} {input output : Bytes}
  {h : Header} {bs : List Batch} {es : List Entry} {u : State} {rs : List Round} {k : Nat}

/-- The position is relative to this occurrence of the batch, not the first
appearance of the same packet or even of the same batch. -/
theorem Execution.at_submission {pre post : List Batch} {b : Batch} {fr : Frame}
    (run : Execution ram x f input output h bs es u rs y k)
    (cut : bs = pre ++ b :: post) (offered : fr ∈ b.submitted) :
    ∃ e ∈ es, e.frame = fr ∧ (pre.flatMap Batch.submitted).length < e.number ∧
      e.number ≤ (pre.flatMap Batch.submitted).length + b.packets.length ∧ b.packets.length ≤ 16 ∧
      (∀ a ∈ es, (pre.flatMap Batch.submitted).length < a.number →
        a.number ≤ (pre.flatMap Batch.submitted).length + b.packets.length → a.frame.owner = fr.owner → a = e) ∧
      ∃ v, Publication ram f h.nonce (start x h) es (Traffic.schedule h bs) k e v ∧
        ∀ tail, readReply (Publish.record (publish v e.frame.owner) e.frame.owner e.response ++ tail) =
          some (h.nonce,e.number,e.frame.owner,e.response,e.post,tail) := by
  obtain ⟨e,he,eq,lo,hi,width,unique⟩ := run.wire.window cut offered
  obtain ⟨v,pub,reply,_⟩ := run.at_entry he
  exact ⟨e,he,eq,lo,hi,width,unique,v,pub,reply⟩

/-- Nothing after the current NEXT is required. Every packet has a live
publication from the incoming machine, within the same turn's price and
wire budget, not an amortized bound depending on the preceding history. -/
theorem Online.respond {b : Batch}
    (p : Online ram x f h input output bs rs es u y k) (ok : Batch.Valid h u b) :
    ∃ r z j, Controller.TurnRun ram f h u y b r z j ∧
      Online ram x f h (input ++ (b.bytes ++ (play u b).acks h.nonce))
        (output ++ (play u b).bytes h.nonce) (bs ++ [b]) (rs ++ [r])
        (es ++ (play u b).entries) (play u b).after z (k+j) ∧
      r.calls.length = b.packets.length + 1 ∧ b.packets.length ≤ 16 ∧
      Scheduler.cost r.calls + j ≤ 272246 ∧ Traffic.batchCost b ≤ 5166 ∧
      ∀ fr ∈ b.submitted, ∃ e ∈ (play u b).entries, e.frame = fr ∧
        u.count < e.number ∧ e.number ≤ u.count + b.packets.length ∧
        ∃ v, Publication ram f h.nonce y (play u b).entries (Traffic.turn h u b) j e v := by
  obtain ⟨r,z,j,step,next⟩ := p.extend ok
  have report := step.drain.1.bounds step.cursor
  have work := (turn_price step).2
  have bill := Traffic.batch_exact ok
  have len := congrArg List.length
    (Sys.KReady.Progress.drain_play (b := b) step.cursor step.drain).2.1
  simp only [List.length_map,bill.entries] at len
  have n := report.calls
  have upper := report.scan
  have count : r.calls.length = b.packets.length + 1 := by
    simp [Round.calls,len]
  refine ⟨r,z,j,step,next,count,by omega,?_,bill.limit,?_⟩
  · rw [Scheduler.cost_exact,count,Round.calls,(step.drain.total step.cursor).1]
    omega
  · intro fr offered
    obtain ⟨e,he,eq⟩ := List.mem_map.mp (ok.permutation.mem_iff.mpr offered)
    obtain ⟨lo,hi⟩ := (play_history u b).position he
    rw [(play_history u b).numbers.1,bill.entries] at hi
    obtain ⟨v,cut⟩ := publication step p.state.2.2.2.2.2 he
    exact ⟨e,he,eq,lo,hi,v,by simpa only [Traffic.turn,List.append_assoc,Controller.receipts] using cut⟩

/-- A uniform clean status window suffices even at the first mask byte.
The bound counts observations, not cycles or waiting time. -/
theorem Execution.progress {status B} (run : Execution ram x f input output h bs es u rs y k)
    (cap : B ≤ 1000000) (fair : ServicePilotWirePoll.Within status B) :
    ∃ j, Traffic.Completion status B B j h bs input output ∧
      Shutdown x y (Traffic.schedule h bs) status j ∧ j ≤ (300 + 5166*bs.length)*B := by
  obtain ⟨j,env⟩ := Traffic.uniform fair 0 (Traffic.schedule h bs)
  obtain ⟨c,d⟩ := run.shutdown cap env
  have limit := c.limit
  rw [Traffic.peak,← Nat.add_mul] at limit
  exact ⟨j,c,d,Nat.le_trans limit (Nat.mul_le_mul_right B (by omega))⟩

/-- Includes all successful searches and the final miss, also for turns
with no paid jobs. Excludes RET from the scheduler and does not count
interrupt handlers, retirement or controller overhead outside price. -/
theorem Execution.envelope (run : Execution ram x f input output h bs es u rs y k) :
    counter y ≤ es.length ∧ es.length ≤ 16*bs.length ∧ k ≤ 271360*bs.length ∧
    Scheduler.cost (rs.flatMap Round.calls) + k ≤ 272246*bs.length ∧
    input.length + output.length ≤ 300 + 5166*bs.length := by
  have hits := (run.rounds.report (by decide)).hits
  rw [run.agreement.count,run.wire.numbers.1] at hits
  have scanned := run.agreement.probes
  have count := run.run.count
  rw [run.wire.numbers.1] at count
  have ticks := run.price_exact.2.2.2
  have ring := run.maximum
  exact ⟨count,by omega,by omega,by omega,(Traffic.session_exact run.wire).limit⟩

private theorem peak_sum (qs : List Sys.KService.Request)
    (jobs : ∀ q ∈ qs, q.input = 255 ∧ q.code = peakCode) :
    (qs.map price).sum = 16960*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨⟨arg,code⟩,rest⟩ := List.forall_mem_cons.mp jobs
    rw [List.map_cons,List.sum_cons,peak_price q arg code,ih rest,List.length_cons]
    omega

/-- A single execution attains the three maxima together: service and
scheduler instructions, wire length and the two-window poll bound. -/
theorem joint_peak (ram : BootByteWalk.Bytes) (initial : XSt) (p : ServicePilotProbeBoot.Plan)
    (f : Inputs) {B D : Nat} (positive : 0 < B) (cap : B ≤ 1000000) (idle : 0 < D) :
    ∃ input output h b es u x rs y k status, Startup.Run ram initial p x ∧
      Execution ram x f input output h [b] es u rs y k ∧
      h.accounts.length = 16 ∧ b.mask = 65535 ∧ es.length = 16 ∧ counter y = 16 ∧
      (∀ q ∈ es.filterMap work, q.input = 255 ∧ q.code = peakCode) ∧
      k = 271360 ∧ Scheduler.cost (rs.flatMap Round.calls) = 886 ∧
      Scheduler.cost (rs.flatMap Round.calls) + k = 272246 ∧ input.length + output.length = 5466 ∧
      Traffic.Completion status B D (5464*B + 2*D) h [b] input output ∧
      Shutdown x y (Traffic.schedule h [b]) status (5464*B + 2*D) := by
  obtain ⟨input,output,h,b,es,u,wire,accts,mask,len,paid,jobs,data⟩ := peak_session
  obtain ⟨x,rs,y,k,boot,run⟩ := execute wire ram initial p f
  have service := run.price_exact.1.trans (peak_sum _ jobs)
  rw [paid] at service
  have hits := (run.rounds.report (by decide)).hits
  rw [run.agreement.count,wire.numbers.1,len] at hits
  have ring := run.scheduler
  have bound := run.agreement.probes
  rw [len,List.length_singleton] at ring
  rw [List.length_singleton] at bound
  have tight : Scheduler.cost (rs.flatMap Round.calls) = 886 := by
    rw [ring,Nat.le_antisymm (show _ ≤ 16 from bound) hits]
  obtain ⟨status,env⟩ := Traffic.last_ready B D positive idle 0 (Traffic.schedule h [b])
  rw [Nat.zero_add,Traffic.budget_eq,run.traffic.data,run.traffic.idle,data] at env
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,boot,run,accts,mask,len,run.invoked.trans paid,jobs,
    service,tight,by rw [tight,service],data,run.shutdown cap env⟩

#print axioms Online.respond
#print axioms Execution.at_submission
#print axioms Execution.progress
#print axioms Execution.envelope
#print axioms joint_peak
end FormLang.Architecture.ServiceResident
