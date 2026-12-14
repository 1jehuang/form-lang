import FormLang.Architecture.ServicePreempt
import FormLang.Architecture.BootRestore

/-! Timer-only histories, from normalized incoming frames through the real
handler, dispatcher wrapper and reload. The gaps are explicit: user execution
and re-entry must frame protected words, and a retiring service hook must
protect the other job. We do not assume a continuing classifier, delivery
fairness, or an infinite execution. Bounds count calls, not cycles. -/
namespace FormLang.Architecture.ServiceTimerChain
open Backend.X64 BootInterrupt BootPair BootCallSite ServiceInterrupts ServicePreempt
open Sys.KBootQuota
open BootWrapped (stack)
open BootSerialAccess (caller)

variable {i j : Bool} {x y z : XSt} {length : Nat} {run : BootProgress.Execution length}
  {irq : Nat → XSt}

private theorem trans (a : Preserves i x y) (b : Preserves i y z) : Preserves i x z :=
  ⟨b.debit.trans a.debit,b.quota.1.trans a.quota.1,
    fun k hk => (b.quota.2 k hk).trans (a.quota.2 k hk)⟩

private theorem other (inc : Incoming x i) (ne : i ≠ j) : Preserves j x (ServicePreempt.post x) := by
  have away : BootExitToReset.Outside i (token j+40) ∧ token j+40 ≠ token i+40 := by
    unfold BootExitToReset.Outside
    cases i <;> cases j <;> first | contradiction | decide
  have a := BootExitToReset.before inc
  refine ⟨?_,ServicePreempt.accounts inc j⟩
  unfold budget ServicePreempt.post classify charge
  dsimp only
  rw [a.job]
  split <;> simp only [XSt.set,XSt.setM,X86.upd,ite_eq_right away.2,a.rest _ away.1]

private def Away (i : Bool) (p : Nat) :=
  (p < stack i - 48 ∨ stack i + 8 ≤ p) ∧ p ≠ 8*slot i ∧ p ≠ 8*result

/-- The CALL stack write, six wrapper saves, two dispatcher stores and
post-RET reload need no frame assumption from the environment. -/
theorem wrapper {k : Nat} {keep : Bool} (rd : Ready y i keep)
    (path : XSteps Dispatch.program 0 (issue service y) 24 z k) (j : Bool) :
    Preserves j y (reload service z) ∧ Quota.Low.View (reload service z) (words y) := by
  obtain ⟨args,en,sv,_,mem,read⟩ := prepare rd
  have sp := (issued rd).2.1
  generalize issue service y = s at args en sv mem read sp path
  obtain ⟨v,native,stop,_,_,_,_,out,hits⟩ := Dispatch.Low.wrapped en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop path native
  have cur : s.r 7 = slot i := args.1
  have dest : s.r 1 = result := args.2.2.2
  have rest (p : Nat) (hp : Away i p) : (reload service z).m.mem p = y.m.mem p := by
    obtain ⟨far,job,res⟩ := hp
    rw [BootRestore.reload_memory (c := service) (hits _ _ read),
      out _ (by unfold Dispatch.Low.Outside; rw [sp]; exact far),Dispatch.Low.writes,cur,dest,mem]
    simp only [X86.upd,ite_eq_right job,ite_eq_right res,ite_eq_right (show p ≠ stack i by omega)]
  have high (a : Nat) (ha : base ≤ a) : (reload service z).m.mem (8*a) = words y a := by
    have lo : stack i+8 ≤ 8*base ∧ 8*slot i < 8*base ∧ 8*result < 8*base := by cases i <;> decide
    apply rest; unfold Away; omega
  refine ⟨⟨rest _ (by unfold Away; cases i <;> cases j <;> decide),
    rest _ (by unfold Away; cases i <;> cases j <;> decide),?_⟩,?_⟩
  · intro d _
    have : base ≤ addr j := by cases j <;> decide
    exact high _ (by omega)
  · intro a ha
    apply high
    rcases ha with rfl | ha
    · omega
    · have : base ≤ 0xc0040 := by decide
      omega

private theorem bypass {trace retire : Hook} (inc : Incoming x i) (vec : vector x = 32)
    (ok : handler trace retire x = some y) : y = finish retire (ServicePreempt.post x) := by
  obtain ⟨cs,rsp,root⟩ := guards ok
  have routeEq := (routing inc).mpr vec
  unfold BootSerialAccess.caller at routeEq
  unfold handler at ok
  unfold ServicePreempt.post caller
  generalize save x = u at ok routeEq rsp root ⊢
  have sp : (u.set 3 (u.m.mem current)).r RSP = (u.set 3 (u.m.mem current)).r 3 + 0x3f50 := rsp
  have cr : (u.set 3 (u.m.mem current)).m.cr3 =
      (u.set 3 (u.m.mem current)).m.mem ((u.set 3 (u.m.mem current)).r 3+8) := root
  simp only [cs,sp,cr,routeEq,beq_self_eq_true,ite_true] at ok
  -- Keep the save term opaque while reducing the option guards.
  change some (finish retire (classify (u.set 3 (u.m.mem current)))) = some y at ok
  exact (Option.some.inj ok).symm

/-- A returning retirement hook owns its own budget and account row.
The wrapper itself has no such privilege. -/
structure HookFrame (i : Bool) (x y : XSt) : Prop where
  peer : ∀ j, i ≠ j → Preserves j x y
  fits : Quota.Low.Fits (words x) → Quota.Low.Fits (words y)

structure Chain (run : BootProgress.Execution length) (irq : Nat → XSt) where
  trace : Hook
  retire : Hook
  handled : Nat → XSt
  returned : Nat → XSt
  incoming : ∀ n, n < length → Incoming (irq n) (run.event n).1
  vector32 : ∀ n, n < length → vector (irq n) = 32
  handle : ∀ n, n < length → handler trace retire (irq n) = some (handled n)
  input : ∀ n, n < length → run.input n = Dispatch.Low.view (issue service (handled n))
  path : ∀ n, n < length → ∃ k, XSteps Dispatch.program 0 (issue service (handled n)) 24 (returned n) k
  hook : ∀ n, n+1 < length → (ServicePreempt.post (irq n)).r 2 = 0 →
    HookFrame (run.event n).1 (ServicePreempt.post (irq n)) (retire.run (ServicePreempt.post (irq n)))
  gap : ∀ n, n+1 < length → ∀ j, Live (run.output n) j →
    Preserves j (reload service (returned n)) (irq (n+1))
  width : ∀ n, n+1 < length → Quota.Low.Fits (words (reload service (returned n))) →
    Quota.Low.Fits (words (irq (n+1)))

namespace Chain
variable (c : Chain run irq)
include c

private theorem ready (n) (hn : n < length) :
    Ready (c.handled n) (run.event n).1 (BootInterrupt.decision (irq n) (run.event n).1) := by
  obtain ⟨u,ok,rd,_⟩ := to_call (c.incoming n hn) c.trace c.retire
  rw [c.handle n hn] at ok
  cases ok; exact rd

/-- The keep bit follows from the actual RDX argument, not a ledger. -/
theorem link (n) (hn : n < length) :
    (run.event n).2 = BootInterrupt.decision (irq n) (run.event n).1 := by
  have abi : BootPair.abi (run.input n) (run.event n).1 (run.event n).2 := (run.enabled n hn).2
  rw [c.input n hn] at abi
  have eq := abi.2.2.1.symm.trans (issued (c.ready n hn)).1.2.2.1
  generalize (run.event n).1 = i, (run.event n).2 = k at eq ⊢
  generalize BootInterrupt.decision (irq n) i = d at eq ⊢
  cases i <;> cases k <;> cases d <;> first | rfl | contradiction

/-- The wrapper in this chain reloads the very token followed by the
execution, including the final jump to the done PC. -/
theorem dispatch {b : ByteArray} (gate : PairedImage.accept b) (n) (hn : n < length) :
    (reload service (c.returned n)).r 0 = (run.output n).mem result ∧
    nextPC service (c.returned n) = if (run.output n).mem result = 0 then
      service.donePC else service.resumePC := by
  obtain ⟨site,eq,_,_,z,path,stop,_,_,ret,pc,res⟩ := BootCallSite.execute gate (c.ready n hn)
  rw [(BootCallSite.linked gate).1] at eq
  cases eq
  obtain ⟨_,actual⟩ := c.path n hn
  obtain ⟨rfl,_⟩ := ret_det stop actual path
  have chosen := ((system (run.event n).1).impl.checked.refines
    (run.safe_input n hn (run.event n).1) (run.enabled n hn) (run.call n hn)).1.2.2.1
  change (run.output n).mem result = BootDispatch.pick
    (resume (run.event n).1 (run.event n).2) ((run.input n).mem (slot (!(run.event n).1))) at chosen
  rw [c.link n hn,c.input n hn] at chosen
  have same (j) : (Dispatch.Low.view (issue service (c.handled n))).mem (slot j) =
      (c.handled n).m.mem (8*slot j) := by
    change (issue service (c.handled n)).m.mem (8*slot j) = _
    rw [(issued (c.ready n hn)).2.2.2.1,X86.upd,
      ite_eq_right (show 8*slot j ≠ stack (run.event n).1 by cases j <;> cases (run.event n).1 <;> decide)]
  rw [same,← res] at chosen
  rw [chosen]; exact ⟨ret,pc⟩

private theorem carry (n) (hn : n+1 < length) (live : Live (run.output n) j)
    (keep : (run.event n).1 = j → (run.event n).2 = true) :
    Preserves j (ServicePreempt.post (irq n)) (irq (n+1)) := by
  have lt : n < length := by omega
  obtain ⟨_,path⟩ := c.path n lt
  apply trans _ (trans (wrapper (c.ready n lt) path j).1 (c.gap n hn j live))
  rw [bypass (c.incoming n lt) (c.vector32 n lt) (c.handle n lt),finish]
  split
  · rename_i zero
    refine trans ((c.hook n hn zero).peer j ?_) ⟨rfl,rfl,fun _ _ => rfl⟩
    intro own
    have bit := (c.link n lt).symm.trans (keep own)
    have reg := (classified (c.incoming n lt) (.tick ((routing (c.incoming n lt)).mpr (c.vector32 n lt)))).1
    change (ServicePreempt.post (irq n)).r 2 = _ at reg
    rw [bit,ite_eq_left rfl,zero] at reg
    exact (show token (run.event n).1 ≠ 0 by cases (run.event n).1 <;> decide) reg.symm
  · exact ⟨rfl,rfl,fun _ _ => rfl⟩

theorem timers (i : Bool) : Timers run irq i where
  delivery n hn own := by subst i; exact ⟨c.incoming n hn,c.vector32 n hn,c.link n hn⟩
  resume n hn own keep := by
    subst i
    apply c.carry n hn _ (fun _ => keep)
    have step := (BootPair.linked.checked.refines (run.safe_input n (by omega))
      (run.enabled n (by omega)) (run.call n (by omega))).1
    have store : (run.output n).mem (slot (run.event n).1) =
        resume (run.event n).1 (run.event n).2 := step.1.1
    rw [keep] at store; exact store
  peer n hn live ne := by
    have step := (BootPair.linked.checked.refines (run.safe_input n (by omega))
      (run.enabled n (by omega)) (run.call n (by omega))).1
    exact trans (other (c.incoming n (by omega)) ne)
      (c.carry n hn ((step.2 i (Ne.symm ne)).trans live) (fun e => False.elim (ne e)))

omit c in
private theorem postFits (inc : Incoming x i) (fits : Quota.Low.Fits (words x)) :
    Quota.Low.Fits (words (ServicePreempt.post x)) := by
  intro k hk
  have bound : base ≤ k := by
    rcases hk with rfl | ha
    · omega
    · have : base ≤ 0xc0040 := by decide
      omega
  have lo : frame i + 120 ≤ 8*base ∧ token i + 40 < 8*base := by cases i <;> decide
  have a := BootExitToReset.before inc
  have eq : words (ServicePreempt.post x) k = words x k := by
    unfold words ServicePreempt.post classify charge
    dsimp only
    rw [a.job]
    split <;> simp only [XSt.set,XSt.setM,X86.upd,ite_eq_right (show 8*k ≠ token i+40 by omega),
      a.rest (8*k) (.inr (by omega))]
  rw [eq]; exact fits k hk

theorem fits (start : Quota.Low.Fits (words (irq 0))) (n) (hn : n < length) :
    Quota.Low.Fits (words (irq n)) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have lt : n < length := by omega
    have p := postFits (c.incoming n lt) (ih lt)
    have h : Quota.Low.Fits (words (c.handled n)) := by
      rw [bypass (c.incoming n lt) (c.vector32 n lt) (c.handle n lt),finish]
      split
      · next zero => exact (c.hook n hn zero).fits p
      · exact p
    obtain ⟨_,path⟩ := c.path n lt
    apply c.width n hn
    intro k hk
    rw [words,(wrapper (c.ready n lt) path false).2 k hk]
    exact h k hk

end Chain

private theorem launchFits {r m u b} (gate : PairedImage.accept b) (a : Launch r m i u)
    (rows : ∀ j, 0xc0040 ≤ j → j < 0xc0040 + 14 → m j < 2^64) : Quota.Low.Fits u := by
  have entry : Quota.Low.Entry (Quota.Low.seed (setup m i) i) (setup m i) i := by
    have small := a.1
    apply Quota.Low.witness
    · intro j hj
      unfold setup select Isa.upd
      split
      · omega
      split
      · decide
      split
      · cases i <;> decide
      rcases hj with h|h
      · contradiction
      · exact rows _ h.1 h.2
    · rw [setup,Isa.upd,ite_eq_left rfl]; omega
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,p⟩,_⟩ := Quota.Low.launch gate a _ entry
  exact p.fits

/-- The ledger produced by any actual pair of launches supplies all initial
account word bounds. Neither an initial Held nor final Fits is required. -/
theorem startFits {r m u b} (gate : PairedImage.accept b) (start : Start r m u) :
    Quota.Low.Fits u := by
  obtain ⟨w,v,⟨_,_,_,clear⟩,a,_,d⟩ := start
  have fit := launchFits gate a (fun j lo hi => by rw [clear,ite_eq_left ⟨lo,hi⟩]; decide)
  exact launchFits gate d (fun j lo hi => fit j (.inr ⟨lo,hi⟩))

private theorem prior {n} (hn : n < length) (live : Live (run.input n) i) :
    Resumed run i n := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have out : Live (run.output n) i := (run.setup n hn i).symm.trans live
    have step := (BootPair.linked.checked.refines (run.safe_input n (by omega))
      (run.enabled n (by omega)) (run.call n (by omega))).1
    have prev : Live (run.input n) i := by
      by_cases own : (run.event n).1 = i
      · subst i; exact (run.enabled n (by omega)).1
      · exact (step.2 i (Ne.symm own)).symm.trans out
    intro k hk own
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
    · subst i
      have store : (run.output k).mem (slot (run.event k).1) =
          resume (run.event k).1 (run.event k).2 := step.1.1
      have eq := out.symm.trans store
      generalize (run.event k).1 = j, (run.event k).2 = d at eq ⊢
      cases j <;> cases d <;> first | rfl | contradiction
    · exact ih (by omega) prev k lt own

def Credit (irq : Nat → XSt) := ∀ i, 0 < budget (irq 0) i ∧ budget (irq 0) i < W64

def total (irq : Nat → XSt) := budget (irq 0) false + budget (irq 0) true

/-- A tenant starting first saves one call. Either tenant may also use the
sum bound when its peer has a smaller budget. -/
def limit (run : BootProgress.Execution length) (irq : Nat → XSt) (i : Bool) :=
  min (total irq) (2 * budget (irq 0) i - if (run.event 0).1 = i then 1 else 0)

private theorem counts (run : BootProgress.Execution length) (i : Bool) (n : Nat) :
    turns run i n + turns run (!i) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [turns,turns]
    cases i <;> cases (run.event n).1 <;> simp only [Bool.not_true,Bool.not_false,
      Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] at ih ⊢ <;> omega

namespace Chain
variable (c : Chain run irq) (credit : Credit irq)
include c credit

/-- No prefix overdraws either initial word, even after its owner stopped.
A still-resumable prefix has at least one credit left. -/
theorem spent (i : Bool) (n) (hn : n ≤ length) :
    turns run i n ≤ budget (irq 0) i ∧
    (Resumed run i n → turns run i n < budget (irq 0) i) := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,fun _ => (credit i).1⟩
  | succ n ih =>
    rw [turns]
    by_cases own : (run.event n).1 = i
    · rw [ite_eq_left own]
      have live : Live (run.input n) i := by rw [← own]; exact (run.enabled n hn).1
      have p := (c.timers i).prefix_safe (credit i).1 (credit i).2 n hn (prior hn live)
      have debit := p.exactDebit
      have pos := p.positive
      refine ⟨by omega,fun all => ?_⟩
      have bit := all n (by omega) own
      obtain ⟨inc,vec,eq⟩ := (c.timers i).delivery n hn own
      have fit := (credit i).2
      apply Nat.lt_of_not_ge
      intro bad
      have off := (tick_returns inc vec pos (by omega) (.inl (by omega))).2
      rw [eq,off] at bit; contradiction
    · rw [ite_eq_right own,Nat.add_zero]
      obtain ⟨le,lt⟩ := ih (by omega)
      exact ⟨le,fun all => lt (fun k hk => all k (by omega))⟩

/-- Every finite prefix, not only a completed one. -/
theorem capacity : length ≤ total irq := by
  have a := (c.spent credit false length (Nat.le_refl _)).1
  have b := (c.spent credit true length (Nat.le_refl _)).1
  have eq : turns run false length + turns run true length = length := counts run false length
  unfold total; omega

private theorem cadence (i : Bool) (n) (hn : n < length) (all : Resumed run i n) :
    let start := if (run.event 0).1 = i then 1 else 0
    n + start ≤ 2 * turns run i n + 1 ∧
    (2 * turns run i n < n + start → (run.event n).1 = i) := by
  dsimp only
  induction n with
  | zero =>
    rw [turns]
    split
    · next own => exact ⟨by decide,fun _ => own⟩
    · exact ⟨by decide,fun h => by omega⟩
  | succ n ih =>
    have prev : Resumed run i n := fun k hk => all k (by omega)
    obtain ⟨le,due⟩ := ih (by omega) prev
    rw [turns]
    by_cases own : (run.event n).1 = i
    · rw [ite_eq_left own]; exact ⟨by omega,fun _ => by omega⟩
    · rw [ite_eq_right own]
      have slack := Nat.le_of_not_lt (fun h => own (due h))
      have p := (c.timers i).prefix_safe (credit i).1 (credit i).2 n (by omega) prev
      exact ⟨by omega,fun _ => run.peer_selected n hn i p.live own⟩

private theorem short (i : Bool) (all : Resumed run i length) : length < limit run irq i := by
  have lt := (c.spent credit i length (Nat.le_refl _)).2 all
  have le := (c.spent credit (!i) length (Nat.le_refl _)).1
  have eq := counts run i length
  have sum : length < total irq := by
    unfold total; cases i <;> simp only [Bool.not_true,Bool.not_false] at le eq <;> omega
  apply Nat.lt_min.mpr
  refine ⟨sum,?_⟩
  have pos := (credit i).1
  by_cases empty : length = 0
  · split <;> omega
  let n := length - 1
  have inside : n < length := by unfold n; omega
  obtain ⟨bound,due⟩ := c.cadence credit i n inside (fun k hk => all k (by omega))
  have last : length = n+1 := by unfold n; omega
  rw [congrArg (turns run i) last,turns] at lt
  split at lt
  · omega
  · next ne => have := Nat.le_of_not_lt (fun h => ne (due h)); omega

/-- Either the first non-resumable timer is within the tighter bound or
this is a strictly short, unterminated prefix. -/
theorem progress (i : Bool) :
    (∃ n, n < limit run irq i ∧ Stop run irq i n) ∨
    (length < limit run irq i ∧ Resumed run i length ∧
      ∀ n, n < length → (run.output n).mem result ≠ 0) := by
  rcases (c.timers i).progress (credit i).1 (credit i).2 with ⟨n,_,s⟩ | ⟨_,all,nz⟩
  · have bound := (c.cadence credit i n s.index s.prior).1
    have pos := s.entry.positive
    have debit := s.entry.exactDebit
    exact .inl ⟨n,Nat.lt_min.mpr ⟨Nat.lt_of_lt_of_le s.index (c.capacity credit),by omega⟩,s⟩
  · exact .inr ⟨c.short credit i all,all,nz⟩

/-- A finite run can stop before the credit limit. Observing terminal zero
is sufficient even then. No call after zero is requested. -/
theorem bounded (i : Bool)
    (enough : limit run irq i ≤ length ∨ ∃ n, n < length ∧ (run.output n).mem result = 0) :
    ∃ n, n < limit run irq i ∧ Stop run irq i n := by
  apply (c.progress credit i).resolve_right
  rintro ⟨lt,_,nz⟩
  rcases enough with ge | ⟨n,hn,zero⟩
  · omega
  · exact nz n hn zero

/-- If all timer continuations are valid, completion is *exactly* at the
sum of the initial words. Early invalid continuations are not hidden. -/
theorem exact_length (valid : ∀ n, n < length → validFrame (irq n) = true)
    (done : ∃ n, n < length ∧ (run.output n).mem result = 0) : length = total irq := by
  have spentAll (i) : turns run i length = budget (irq 0) i := by
    obtain ⟨n,_,s⟩ := c.bounded credit i (.inr done)
    have last := s.cause.resolve_right (by rw [valid n s.index]; decide)
    have enough (k : Nat) (hk : n < k) : turns run i n + 1 ≤ turns run i k := by
      induction k with
      | zero => omega
      | succ k ih =>
        rw [turns]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
        · rw [ite_eq_left s.own]; exact Nat.le_refl _
        · exact Nat.le_trans (ih lt) (Nat.le_add_right _ _)
    exact Nat.le_antisymm (c.spent credit i length (Nat.le_refl _)).1
      (last ▸ enough length s.index)
  have eq : turns run false length + turns run true length = length := counts run false length
  rw [spentAll,spentAll] at eq
  exact eq.symm

end Chain

private theorem little (b : ByteArray) (off n : Nat) : Sys.KBootPages.le b off n < 256^n := by
  induction n generalizing off with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Sys.KBootPages.le,Nat.pow_succ]
    have := ih (off+1)
    have : (b[off]?.getD 0).toNat < 256 := UInt8.toNat_lt _
    omega

/-- Relate the IRQ to the image and the output ledger of quota launch, not
by equating the whole RAM (which would preclude stack and gate writes).
The image check alone does not certify nonzero timer words. -/
structure Loaded (b : ByteArray) (x : XSt) : Prop where
  ledger : ∃ r m, Start r (BootPair.initialWord b) m ∧ Quota.Low.View x m ∧
    ∀ i, Same i m (words x)
  load : ∀ i, budget x i = BootPair.initialWord b (slot i + 5)
  nonzero : ∀ i, BootPair.initialWord b (slot i + 5) ≠ 0

variable {b : ByteArray}

theorem Loaded.credit (h : Loaded b (irq 0)) : Credit irq := by
  intro i
  rw [h.load]
  exact ⟨Nat.pos_of_ne_zero (h.nonzero i),little b _ 8⟩

/-- First stop and actual retirement from the same IRQ. The reset, finish,
replay rejection and scan are the existing staged ABI observations, not an
assumption that the abstract `Hook.run` implements those instructions. -/
theorem Chain.retireAt (c : Chain run irq) (gate : PairedImage.accept b) (cert : Receipt.accept b)
    (loaded : Loaded b (irq 0)) (i : Bool)
    (enough : limit run irq i ≤ length ∨ ∃ n, n < length ∧ (reload service (c.returned n)).r 0 = 0)
    (ready : ∀ n, n < length → (run.event n) = (i,false) →
      BootTraceSample.Metadata (irq n) i b ∧ BootExitToReset.DataHits (irq n) i)
    (scratch : Nat → Nat) :
    ∃ n, n < limit run irq i ∧ Stop run irq i n ∧ ∃ t w a f z,
      XSteps Scrub.reset 0 (resetEntry (caller (irq n))) 28 t 11283 ∧
      Reset scratch (words (resetEntry (caller (irq n)))) (data i) 1024 w ∧
      Quota.Low.Effect b i .finish (Quota.Low.seed (select w i) i) f a 1 ∧
      Quota.Low.Effect b i .reserve (Quota.Low.reenter i f) z a 0 ∧
      ServiceLifecycle.endService t.m.mem (t.r 3) f z = some i ∧ Held a i (gas b i) true ∧
      Same (!i) (words (irq n)) a ∧ BootQuotaChain.NoReplay a i := by
  have done := enough.imp_right (by
    rintro ⟨k,hk,zero⟩
    exact ⟨k,hk,(c.dispatch gate k hk).1.symm.trans zero⟩ :
      _ → ∃ k, k < length ∧ (run.output k).mem result = 0)
  obtain ⟨n,lt,s⟩ := c.bounded loaded.credit i done
  obtain ⟨_,m,start,view,rows⟩ := loaded.ledger
  have live := (BootQuotaChain.started start i).move (rows i)
  have fit : Quota.Low.Fits (words (irq 0)) := by
    intro k hk
    rw [words,view k hk]; exact startFits gate start k hk
  have bit := (c.timers i).delivery n s.index s.own
  obtain ⟨md,hits⟩ := ready n s.index (Prod.ext s.own (bit.2.2.trans s.off))
  exact ⟨n,lt,s,s.retire (c.timers i) live gate cert md hits (c.fits fit n s.index) scratch⟩

end FormLang.Architecture.ServiceTimerChain
