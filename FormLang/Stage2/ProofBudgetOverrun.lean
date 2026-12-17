import FormLang.Stage2.ProofBudgetShorten
import FormLang.Stage2.HostPortTraceMap

/-!
# Exactly where an undersized audit cuts an existing execution

The first late guest is selected by *occurrence*, not by a maximum or
membership. Its real CPU at the shorter limit is a proper prefix of the
very invocation that returned. Its pushed caller and earlier machine
thread are shared with the full execution.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State Steps returnIP fetch tick)
open HostPort (Window Deep Request push Stack Mapped)
open HostPort.Invoke (Start invocation same_env)
open HostedProof (Event Guest GuestCommand)
open ProofDriver (Invocation RAM Same)
open ProofDriver.Budget (audit ports Return Problem reachedSlots)

variable {seed : Bytes} {w : Window} {d : Deep w 248} {e : Event} {m : RAM}
  {site target fuel n : Nat} {u entered z : State} {r : Invocation}
open ProofDriver.Budget (clear invoke invoke_count)
open HostedProof (St Clean Dispatch)
open LinuxSeed (address imageBase)
variable {pc dst : Nat} {x y : State} {regs0 : Registers} {a : St}
  {h dirty : RAM} {es pre rest : List Event} {p : ProofSource.Plan} {files : Files}
  {snap : TermQuote.Snapshot}
open ProofDriver.Budget (Before reached_at problem_iff invoke_iff clear_iff slot_clear Incomplete)
variable {i more : Nat} {caller : State}
open ProofDriver.Budget (reachedCounts)
variable {tr : ProofDriver.Trace}

private theorem cut_steps {env : Hardware.MemoryAccess.Env}
    (path : Steps seed env pc x dst y n) (le : fuel ≤ n) :
    ∃ atPC u, Steps seed env pc x atPC u fuel ∧ Steps seed env atPC u dst y (n-fuel) := by
  induction path generalizing fuel with
  | refl => cases Nat.eq_zero_of_le_zero le; exact ⟨_,_,.refl,.refl⟩
  | step get tick tail ih =>
    cases fuel with
    | zero => exact ⟨_,_,.refl,.step get tick tail⟩
    | succ k =>
      obtain ⟨_,_,before,after⟩ := ih (Nat.le_of_succ_le_succ le)
      exact ⟨_,_,.step get tick before,by rwa [Nat.succ_sub_succ_eq_sub]⟩

/-- The same invocation, stopped at the new limit. -/
structure Inside (seed : Bytes) (w : Window) (fuel : Nat) (r : Invocation) : Prop where
  late : fuel < r.count
  split : ∃ atPC u, Steps seed w.env r.start r.initial atPC u fuel ∧ atPC ≠ returnIP ∧
    Steps seed w.env atPC u returnIP r.final (r.count-fuel)
  no_return : ¬ ∃ k z, k ≤ fuel ∧ Steps seed w.env r.start r.initial returnIP z k

private theorem inside (ok : LinuxSeed.verify seed = true)
    (path : Steps seed w.env r.start r.initial returnIP r.final r.count)
    (late : fuel < r.count) : Inside seed w fuel r := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  have no : ¬ ∃ k z, k ≤ fuel ∧ Steps seed w.env r.start r.initial returnIP z k := by
    rintro ⟨k,z,le,p⟩
    have eq := (p.boundary_unique file (.inl rfl) path (.inl rfl)).2.2
    exact Nat.not_lt_of_le le (eq.symm ▸ late)
  obtain ⟨p,s,head,tail⟩ := cut_steps path (Nat.le_of_lt late)
  exact ⟨late,⟨p,s,head,fun eq => no ⟨fuel,s,Nat.le_refl _,eq ▸ head⟩,tail⟩,no⟩

/-- Earlier ranks of the completed run all fit. -/
theorem FirstCall.counts_before (c : FirstCall seed w fuel x h pc i e m target entered)
    (ok : LinuxSeed.verify seed = true) (input : ProofDriver.Input h p.emit)
    (le : fuel ≤ more) (order : CountOrder seed w more x h es y) :
    ∀ k < i, ∃ n, (reachedCounts seed more h)[k]? = some n ∧ n ≤ fuel := by
  intro k lt
  obtain ⟨_,_,hit,pass⟩ := c.prior k lt
  have same := reached_at (i := k) ok input le (fun j hj => c.prior j (Nat.lt_trans hj lt))
  have bound : k < (guestEvents es).length := by
    rw [order.slots]; exact (List.getElem?_eq_some_iff.mp (same.trans hit)).choose
  obtain ⟨_,_,_,_,_,_,_,_,_,slot,long,_,count,measured⟩ := order.get (List.getElem?_eq_getElem bound)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((same.trans hit).symm.trans slot))
  obtain ⟨_,short,_⟩ := clear_iff.mp pass
  have ret := (invoke_iff ok).mp short
  have next := (invoke_iff ok).mpr (show Return seed more _ _ _ from
    {ret with count := Nat.le_trans ret.count le})
  cases Option.some.inj (next.symm.trans long)
  exact ⟨_,measured,by rw [count]; exact ret.count⟩

structure Overrun (seed : Bytes) (w : Window) (more fuel : Nat) (pc : Nat) (x : State)
    (h : RAM) (es : List Event) (y : State) : Prop where
  shared : ∃ pre e rest m site caller v post r, ∃ d : Deep w 248,
    let i := (guestEvents pre).length
    es = pre ++ e :: rest ∧
    FirstCall seed w fuel x h pc i e m r.start r.initial ∧
    Earlier seed w fuel h pc x (site+31) caller pre ∧
    Thread seed w more [] pc x (site+31) caller pre ∧
    HostPort.Action seed w (service seed) pre e site caller (push w site caller) 0x348 v post ∧
    HostPort.Invoke.Run seed d e site (push w site caller) v r ∧ v.mem = r.final.mem ∧
    Thread seed w more (pre ++ [e]) (site+40) post returnIP y rest ∧
    Clean seed e.command r ∧ Inside seed w fuel r ∧ r.count ≤ more ∧
    (reachedCounts seed more h)[i]? = some r.count ∧
    ∀ k < i, ∃ n, (reachedCounts seed more h)[k]? = some n ∧ n ≤ fuel

theorem Direct.overrun (direct : Direct seed w more x h a es tr y)
    (ok : LinuxSeed.verify seed = true) (input : ProofDriver.Input h p.emit) (stack : Stack w)
    (addr : address seed 21 = some (imageBase+pc)) (bad : Incomplete seed fuel h) :
    Overrun seed w more fuel pc x h es y := by
  have tests := direct.passed ok
  have order := direct.count_order ok tests
  have le : fuel ≤ more := by
    apply Nat.le_of_not_lt
    intro gt
    exact Bool.false_ne_true (((ProofDriver.Budget.incomplete_iff ok).mp bad).symm.trans
      (ProofDriver.Budget.stable ok input tests (Nat.le_of_lt gt)).1)
  obtain ⟨i,cmd,m,hit,gap,prior⟩ := first_problem_slot ok bad
  have same := reached_at (i := i) ok input le prior
  have bound : i < (guestEvents es).length := by
    rw [order.slots]; exact (List.getElem?_eq_some_iff.mp (same.trans hit)).choose
  obtain ⟨ev,found⟩ : ∃ ev, (guestEvents es)[i]? = some ev := ⟨_,List.getElem?_eq_getElem bound⟩
  obtain ⟨pre,rest,pos,rfl,guest,_,_,b,_,slot,long,disp,count,measured⟩ := order.get found
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((same.trans hit).symm.trans slot))
  obtain ⟨r,⟨start,site,caller,u,v,post,d,at21,before,act,run,memory,tail⟩,limit,clean⟩ :=
    direct.physical_at pos guest
  have ip := Nat.add_left_cancel (Option.some.inj (at21.symm.trans addr))
  have pushed := act.pushed stack
  subst start u
  have early := order.earlier ok input le ⟨ev :: rest,pos.symm⟩ prior before
  have first : FirstCall seed w fuel x h pc (guestEvents pre).length ev _ r.start r.initial :=
    ⟨⟨pre,site,caller,rfl,early,act.called,fun _ => {run.request with},d,run.launched⟩,
     guest,disp.input,hit,prior,gap,bad⟩
  obtain ⟨_,_,_,another,_,late⟩ := first.remeasure input ok tests
  cases Option.some.inj (long.symm.trans another)
  have eq := invoke_count ok guest run.nested run.fresh disp.input long
  rw [count,← eq] at measured
  exact ⟨pre,ev,rest,_,site,caller,v,post,r,d,pos,first,early,before,act,run,memory,tail,clean,
    inside ok run.interior (by rwa [eq]),limit,measured,first.counts_before ok input le order⟩

end FormLang.Stage2.ProofGate.Port
