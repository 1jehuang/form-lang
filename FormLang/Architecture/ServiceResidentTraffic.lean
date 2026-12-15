import FormLang.Architecture.ServiceResidentTrafficAck
import FormLang.Architecture.ServiceResidentTrafficProgress
import FormLang.Architecture.ServiceResidentIdleWake

/-!
# Resident service port accounting

`oracle_traffic` starts with an accepted byte capture. `session_progress`
uses independent bounded (B) and idle (D) clean readiness assumptions.
`sharp` witnesses simultaneous attainment, including the zero-batch case.
Only COM1 data and line-status operations are counted. UART setup, idle
handler EOI, terminal debug exit, elapsed time and host behavior are outside
this metric. The controller's order, register and port premises are described
in TrafficOrder, TrafficLoops, TrafficSites and TrafficPoll. Neither an ELF
check nor a capture alone certifies that a machine executed this projection.
-/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Traffic
open Sys.KResident
open ServicePilotWirePoll (Status)

/-- Cost of successful status polling for a session with `data` completed
transfers in `n` batches, with one idle read per batch and one for drain. -/
def pollLimit (B D n data : Nat) := (data-(n+1))*B + (n+1)*D

def peak (B D n : Nat) := (299 + 5165*n)*B + (n+1)*D

structure Completion (s : Status) (B D j : Nat) (h : Header) (rs : List Batch)
    (input output : Bytes) : Prop where
  transferred : Walk s 0 (schedule h rs) j true (schedule h rs)
  min : input.length + output.length ≤ j
  max : j ≤ pollLimit B D rs.length (input.length + output.length)
  limit : j ≤ peak B D rs.length
  ports : j + (input.length + output.length) ≤ peak B D rs.length + 300 + 5166*rs.length

variable {input output : Bytes} {h : Header} {rs : List Batch} {es : List Entry} {u : State}
  {s : Status} {B D i j k : Nat}

theorem session_progress (run : Session input output h rs es u) (cap : B ≤ 1000000)
    (env : Supply s B D 0 (schedule h rs) j) : Completion s B D j h rs input output := by
  have bytes := (session_exact run).limit
  have order := ordered run
  obtain ⟨moved, low, high⟩ := env.progress cap
  rw [Nat.zero_add, order.data] at low
  rw [Nat.zero_add, budget_eq, order.data, order.idle] at high
  have ordinary : input.length + output.length - (rs.length+1) ≤ 299 + 5165*rs.length := by omega
  have limit : j ≤ peak B D rs.length := Nat.le_trans high
    (Nat.add_le_add_right (Nat.mul_le_mul_right B ordinary) _)
  exact ⟨moved, low, high, limit, by omega⟩

theorem oracle_traffic (ok : oracle input = some output) :
    Linked resident ∧ ∃ h rs es u, Session input output h rs es u ∧
      Invoice input output h rs es u ∧ Ordered (schedule h rs) input output rs.length ∧
      ∀ s B D j, B ≤ 1000000 → Supply s B D 0 (schedule h rs) j →
        Completion s B D j h rs input output := by
  obtain ⟨h,rs,es,u,run,bill⟩ := oracle_exact ok
  exact ⟨linked,h,rs,es,u,run,bill,ordered run,fun _ _ _ _ => session_progress run⟩

/-- Exactly one possibly idle byte in the whole turn. For example with
`B = 1000000` this gives at most 5,165,000,000 ordinary polls plus D. -/
theorem batch_progress {st b} (ok : Batch.Valid h st b) (cap : B ≤ 1000000)
    (env : Supply s B D i (turn h st b) j) :
    Walk s i (turn h st b) j true (turn h st b) ∧ i + batchCost b ≤ j ∧
      j ≤ i + ((batchCost b-1)*B + D) ∧ j ≤ i + (5165*B + D) := by
  obtain ⟨tr,low,high⟩ := env.progress cap
  obtain ⟨cost,idle⟩ := turn_cost ok
  rw [cost] at low
  rw [budget_eq, cost, idle, Nat.one_mul] at high
  have limit : batchCost b-1 ≤ 5165 := by have := (batch_exact ok).limit; omega
  exact ⟨tr,low,high,Nat.le_trans high (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right B limit) _) _)⟩

/-- The minimum is achieved on the constant clean ready stream. -/
theorem immediate (run : Session input output h rs es u) :
    Walk (fun _ => 0x21) 0 (schedule h rs) (input.length + output.length) true (schedule h rs) := by
  obtain ⟨j,env⟩ := uniform (ServicePilotWirePoll.immediate 0) 0 (schedule h rs)
  have complete := session_progress run (by decide) env
  have lo := complete.min
  have hi := complete.max
  have le : idles (schedule h rs) ≤ (schedule h rs).length := List.filter_sublist.length_le
  rw [(ordered run).idle, (ordered run).data] at le
  unfold pollLimit at hi
  rw [show input.length + output.length = j by omega]
  exact complete.transferred

/-- Tight for any positive pair of per-byte windows, even D above one
million. The capture is accepted by the executable oracle and the poll
witness uses one chronologically indexed line-status stream. -/
theorem sharp (n : Nat) (room : 16*n < 2^64) (bpos : 0 < B) (cap : B ≤ 1000000)
    (dpos : 0 < D) :
    ∃ input output h rs es u s, oracle input = some output ∧ Session input output h rs es u ∧
      rs.length = n ∧ (∀ b ∈ rs, batchCost b = 5166) ∧
      input.length + output.length = 300 + 5166*n ∧
      Supply s B D 0 (schedule h rs) (peak B D n) ∧
      Walk s 0 (schedule h rs) (peak B D n) true (schedule h rs) := by
  obtain ⟨input,output,h,rs,es,u,ok,run,len,tight,rx,tx⟩ := attainable n room
  obtain ⟨s,env⟩ := last_ready B D bpos dpos 0 (schedule h rs)
  have data : input.length + output.length = 300 + 5166*n := by omega
  rw [Nat.zero_add, budget_eq, (ordered run).data, (ordered run).idle, len, data,
    show 300 + 5166*n - (n+1) = 299 + 5165*n by omega] at env
  exact ⟨_,_,_,_,_,_,_,ok,run,len,tight,data,env,(env.progress cap).1⟩

/-- No uniform LSR bound follows from a capture alone. Even if all
ordinary bytes are immediately ready, the stop mask can take arbitrarily
many successful wakeups before its first ready observation. -/
theorem unbounded_idle (run : Session input output h rs es u) (bound : Nat) :
    ∃ s j, bound < j ∧ Supply s 1 (bound+1) 0 (schedule h rs) j ∧
      Walk s 0 (schedule h rs) j true (schedule h rs) := by
  obtain ⟨s,env⟩ := last_ready 1 (bound+1) (by decide) (by omega) 0 (schedule h rs)
  refine ⟨s,_,?_,env,(env.progress (by decide)).1⟩
  rw [budget_eq, (ordered run).idle, Nat.succ_mul]
  omega

/-- The serial prefix through the given bytes of `e`'s ticket. -/
def toAck (h : Header) (b : Batch) (pre : List Entry) (e : Entry) (seen : Bytes) :=
  intake b ++ exchange h.nonce pre ++ send (e.bytes h.nonce) ++ receive seen

/-- Exact serial cut *inside* the acknowledgement of `e`, at any of its
17 bytes. `failure` can be supplied by `timeout` or `errored`. Uniqueness
rules out a competing run reaching another reply or NEXT. -/
theorem ack_poll_cut {st b pre e post seen x left}
    (cut : (play st b).entries = pre ++ e::post) (splitAck : e.ack h.nonce = seen ++ x::left)
    (front : Walk s i (toAck h b pre e seen) j true (toAck h b pre e seen))
    (failure : Poll s j (.rx x) k false) :
    Walk s i (turn h st b) k false (toAck h b pre e seen) ∧
      seen.length < 17 ∧ (stream true (toAck h b pre e seen)).length = 35*(pre.length+1) := by
  have parts : turn h st b = toAck h b pre e seen ++ .rx x ::
      (receive left ++ exchange h.nonce post ++ advance (play st b).after.count) := by
    simp [turn, toAck, cut, exchange, receive, splitAck]
  have size := (e.length h.nonce).1
  rw [splitAck, List.length_append, List.length_cons] at size
  rw [parts]
  refine ⟨?_,by omega,?_⟩
  · simpa only [List.append_nil] using front.append (Walk.stop (ops :=
      receive left ++ exchange h.nonce post ++ advance (play st b).after.count) failure)
  · simp only [toAck, stream_append, (intake_exact b).2.1, (exchange_exact h.nonce pre).2.1,
      send_stream, receive_stream, ite_true, List.length_append, List.length_nil,
      (entries_length pre h.nonce).2, (e.length h.nonce).2]
    omega

open ServiceResidentIdle (Mode Returned Wake TimerOnly)
open Hardware.ServiceIrq (Inputs Fair)

/-- Discharge one mask wait under the existing IRQ0 input and no-bypass
premises. This bounds IRQ observation slots for one HLT only. It says
nothing about how many HLTs precede UART readiness. -/
theorem idle_return (miss : Quiet s false i (k+1)) {x : Sys.X86Trap.St}
    (mode : Mode x) (caller : x.mem x.rsp = 0x11e484)
    {t : Hardware.ServiceIrq.Trace} {P L : Nat} (inputs : Inputs t 32 P)
    (fair : Fair t 32 L) (only : TimerOnly t) :
    ServiceResidentImage.target resident (0x11e000 + idleAt s i k) = some 0x1005f9 ∧
    ∃ n, n < P+L ∧ (∀ j, j < n → t.event j = none) ∧ t.event n = some 32 ∧
      (t.post n).pending 32 = false ∧ Wake resident (t.pre n) x ∧
      ∃ y, Returned x y ∧ y.rip = 0x11e484 := by
  have busy := miss k (Nat.lt_succ_self _)
  simp only [Bool.false_eq_true, ↓reduceIte] at busy
  have call : idleAt s i k = 0x47f := by simp [idleAt, idle_pc, busy.1, busy.2]
  have ports := (ServiceResidentImage.parts resident_image).2.2.1
  simp only [ServiceResidentImage.startup, Bool.and_eq_true] at ports
  obtain ⟨n,lt,prior,event,clear,w⟩ := ServiceResidentIdle.progress resident_idle
    resident_checks.idt ports.1.2 mode inputs fair only
  obtain ⟨a,irq,post,y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ret⟩ := w.path
  refine ⟨?_,n,lt,prior,event,clear,w,y,ret,ret.pc.trans caller⟩
  simp only [call, ServiceResidentImage.target, residentView.le, resident_size]
  decide +kernel

#print axioms oracle_traffic
#print axioms sharp
#print axioms immediate
#print axioms unbounded_idle
#print axioms ack_poll_cut
#print axioms idle_return

end FormLang.Architecture.ServiceResidentWitnessElf.Traffic
