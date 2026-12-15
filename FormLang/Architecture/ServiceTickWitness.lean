import FormLang.Architecture.ServiceTickWindow
import FormLang.Architecture.BootExitContext
import FormLang.Backend.X64ShippedPaired
import FormLang.Backend.X64StagedPolicy
import FormLang.Backend.X64StagedReceipt

/-! A six-call witness at the staged dispatcher and normalized IRQ boundaries.
The IRQ frames are supplied independently, not a continuous machine execution. -/
namespace FormLang.Architecture.ServiceTickWitness
open Backend.X64 Backend.X64.Dispatch BootNativeExecution BootPair
open Backend.X64ShippedAccept Backend.X64ShippedPaired

private def retain (n : Nat) := decide (n < 4)
private def turn (n : Nat) := decide (n % 2 = 1)
private def balance (n : Nat) (i : Bool) := 3 - (n + if i then 0 else 1) / 2

private theorem alternating (h : History 6) (policy : h.keep = retain) (n : Nat) (hn : n < 6) :
    h.caller n = turn n := by
  induction n with
  | zero => exact h.first
  | succ n ih =>
    have both (k : Nat) (hk : k ≤ 4) (i : Bool) : Live (Low.view (h.input k)) i := by
      induction k generalizing i with
      | zero => exact h.initial i
      | succ k prev =>
        unfold Live
        rw [h.setup k (by omega)]
        by_cases eq : i = h.caller k
        · rw [eq,h.output_memory k (by omega)]
          have post := ((system (h.caller k)).impl.checked.refines
            (h.execution.safe_input k (by omega) _) (h.execution.enabled k (by omega))
            (h.execution.call k (by omega))).1.1
          change (h.sourceOutput k).mem (slot (h.caller k)) = resume (h.caller k) (h.keep k) at post
          rw [post,policy,show retain k = true from decide_eq_true (by omega)]
          rfl
        have peer : i = !(h.caller k) := by
          revert eq; generalize h.caller k = a; cases i <;> cases a <;> decide
        rw [peer,h.peer_preserved k (by omega)]
        exact prev (by omega) _
    apply h.execution.peer_selected n hn _ (both n (by omega) _)
    change h.caller n ≠ turn (n+1)
    rw [ih (by omega)]
    simp only [turn,ne_eq,decide_eq_decide]
    omega

private theorem history : ∃ h : History 6, h.keep = retain := by
  obtain ⟨start,ready,_⟩ := BootImageEntry.admitted staged_paired
  generalize BootImageEntry.prepare staged = x at start ready
  obtain ⟨le,active,_⟩ := count_spec x retain 6
  have full : count x retain 6 = 6 := by
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro short
    obtain ⟨n,m,lt,bound,off,_⟩ := (stopped x retain 6 start ready).mp short
    simp [retain] at off
    omega
  rw [full] at active
  exact ⟨execution x retain 6 start (fun n _ => input_entry ready retain n) active,rfl⟩

open BootInterrupt ServiceExitGate

private def tick : Trap := ⟨32,0,0x200000,0x202,0x205000,0x1b,fun _ => 0,false⟩

/-- Project just the caller's private budget word before installing the trap. -/
private def projected (s : XSt) (i : Bool) (q : Nat) : XSt :=
  {s with m := {s.m with mem := fun a => if a = token i + 40 then q else s.m.mem a}}

private theorem normalized {b i s} (c : ContextAt b i s) (q : Nat) :
    let x := install (projected s i q) i tick
    Incoming x i ∧ x.m.mem (x.r RSP) = 32 ∧ x.m.mem (token i+40) = q ∧
    decision x i = keep 32 q true := by
  intro x
  have ctx : ContextAt b i (projected s i q) := by
    refine ⟨⟨c.stackPage,c.jobs,c.resultPage⟩,?_,?_,?_⟩
    · simpa [projected] using c.root
    · simpa [projected] using c.other
    · simpa [projected,BootTraceSample.Metadata] using c.metadata
  obtain ⟨inc,_,vec,_⟩ := installed_exit ctx tick
  have small : current < token i ∧ token i + 40 < BootInterrupt.frame i := by
    cases i <;> decide
  have word : x.m.mem (token i+40) = q := by
    have ne (d : Nat) : token i + 40 ≠ BootInterrupt.frame i + 120 + d := by omega
    have base : token i + 40 ≠ BootInterrupt.frame i + 120 := ne 0
    have cur : token i + 40 ≠ current := by omega
    simp only [x,install,projected,ite_eq_right cur,ite_eq_right base,ite_eq_right (ne _),ite_true]
  refine ⟨inc,vec,word,?_⟩
  change x.m.mem (x.r RSP) = 32 at vec
  have sp : x.r RSP = BootInterrupt.frame i + 120 := inc.sp
  rw [BootInterrupt.decision,vec,word,sp]
  have ne (d : Nat) : BootInterrupt.frame i + 120 + d ≠ current := by omega
  simp [x,install,ne,tick]
  rfl

private theorem next_balance (n : Nat) (i : Bool) :
    balance (n+1) i = if turn n = i then balance n i - 1 else balance n i := by
  cases i <;> simp [balance,turn] <;> split <;> omega

private theorem debit (n : Nat) (hn : n < 6) :
    keep 32 (balance n (turn n)) true = retain n ∧
    ∀ i, balance (n+1) i = if turn n = i then dec (balance n i) else balance n i := by
  have paid : balance n (turn n) = 3 - n / 2 := by
    simp [balance,turn]; split <;> omega
  have big : 3 < W64 := by decide
  obtain ⟨sub,on⟩ := timer (n := balance n (turn n)) (by omega) (by omega) true
  constructor
  · rw [on,paid]; simp [retain]; omega
  intro i
  rw [next_balance]
  split
  · rename_i eq; rw [← eq,sub]
  · rfl

private theorem ledger (h : History 6) (policy : h.keep = retain) :
    ∃ tr : BootIRQBudget.Trace h, (∀ i, tr.remaining 0 i = 3) ∧ ∀ n, tr.timer n = true := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  generalize staged = b at cert
  let s (i : Bool) := supervisor (BootExitContext.kernel b i) (BootExitContext.user b i)
  have ctx (i : Bool) : ContextAt b i (s i) :=
    BootExitContext.from_record cert (BootExitContext.user b i) (fun _ => rfl)
  let irq (n : Nat) := install (projected (s (h.caller n)) (h.caller n)
    (balance n (h.caller n))) (h.caller n) tick
  have facts (n : Nat) := normalized (ctx (h.caller n)) (balance n (h.caller n))
  have vec (n : Nat) : (irq n).m.mem ((irq n).r RSP) = 32 := (facts n).2.1
  have bit (n : Nat) (hn : n < 6) : h.keep n = BootInterrupt.decision (irq n) (h.caller n) := by
    refine Eq.trans ?_ (facts n).2.2.2.symm
    rw [policy,alternating h policy n hn,(debit n hn).1]
  refine ⟨⟨irq,balance,?_,fun n _ => (facts n).1,fun n _ => (facts n).2.2.1,bit,?_⟩,
    fun i => by cases i <;> rfl,fun n => decide_eq_true (vec n)⟩
  · intro i; cases i <;> decide
  · intro n hn i
    simp only [vec n,and_true,alternating h policy n hn]
    exact (debit n hn).2 i

/-- Every observation has its own timer call, even without an unfinishedness
hypothesis. This witnesses the accounting premise of `six_tick_retirement`. -/
theorem six_tick_witness :
    ∃ run : History 6, ∃ tr : BootIRQBudget.Trace run, ∃ t : Hardware.ServiceIrq.Trace,
      (∀ i, tr.remaining 0 i = 3) ∧ Hardware.ServiceIrq.Inputs t 32 1 ∧
      Hardware.ServiceIrq.Fair t 32 0 ∧ Nonempty (ServiceTickWindow.Accounting t tr 6) ∧
      run.Finished := by
  obtain ⟨run,policy⟩ := history
  obtain ⟨tr,initial,timers⟩ := ledger run policy
  obtain ⟨t,inputs,fair⟩ := Hardware.ServiceIrq.fair_witness 32 (Nat.zero_lt_succ 0)
  have service : Nonempty (ServiceTickWindow.Accounting t tr 6) :=
    ⟨⟨id,fun _ le => le,fun n _ => Nat.le_succ n,
      fun n _ _ => ⟨n,Nat.le_refl n,Nat.lt_succ_self n,timers n⟩⟩⟩
  exact ⟨run,tr,t,initial,inputs,fair 0,service,
    ServiceTickWindow.six_tick_retirement (tr := tr) inputs (fair 0)
      (by rw [initial,initial]; exact Nat.le_refl 6) (fun _ => service)⟩

end FormLang.Architecture.ServiceTickWitness
