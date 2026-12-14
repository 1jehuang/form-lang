import FormLang.Architecture.ServiceInterrupts
import FormLang.Architecture.BootProgress

/-! # Finite timer prefixes for one SERVICE tenant

Count calls, not cycles. The environment supplies normalized timers on this
job's turns and preserves the charged budget and the job's quota row through
setup and intervening work. Peer turns need not be timers. Dispatch and live
slots follow `BootProgress.Execution`. No fairness of IRQ delivery, progress
of returning hooks, or infinite execution is inferred from the machine.
-/
namespace FormLang.Architecture.ServicePreempt
open Backend.X64 BootInterrupt BootSerialAccess BootExitToReset ServiceInterrupts
open Sys.KBootQuota
open BootPair (token slot Live)

variable {i : Bool} {x : XSt}

/-- The actual timer projection, including the save and DECQ. -/
def post (x : XSt) := classify (caller x)

private theorem unchanged (h : Incoming x i) (a : Nat) (out : Outside i a)
    (ne : a ≠ token i + 40) : (post x).m.mem a = x.m.mem a := by
  have c := before h
  unfold post classify charge
  dsimp only
  rw [c.job]
  split
  · simp only [XSt.set,XSt.setM,X86.upd,ite_eq_right ne,c.rest a out]
  · simp only [XSt.set,c.rest a out]

/-- Even the final timer leaves both account rows and saved amounts intact
at classification. Later peer work only has to protect the target's row. -/
theorem accounts (h : Incoming x i) (j : Bool) : Same j (words x) (words (post x)) := by
  constructor
  · exact unchanged h _ (.inl (by cases i <;> cases j <;> decide))
      (by cases i <;> cases j <;> decide)
  · intro k _
    have hi : frame i + 120 ≤ 8 * addr j ∧ token i + 40 < 8 * addr j := by
      cases i <;> cases j <;> decide
    exact unchanged h (8 * (addr j + k)) (.inr (by omega)) (by omega)

/-- What must survive between snapshots. No restriction on other rows,
registers, continuation validity, or the peer's budget. -/
structure Preserves (i : Bool) (x y : XSt) : Prop where
  debit : budget y i = budget x i
  quota : Same i (words x) (words y)

variable {length : Nat} {run : BootProgress.Execution length} {irq : Nat → XSt}

/-- `irq n` is the snapshot before dispatch call `n`. The target's turns
are linked to the interrupt decision. There is no next-state requirement
after a nonresumable decision, nor at a truncated prefix boundary. -/
structure Timers (run : BootProgress.Execution length) (irq : Nat → XSt) (i : Bool) : Prop where
  delivery : ∀ n, n < length → (run.event n).1 = i →
    Incoming (irq n) i ∧ vector (irq n) = 32 ∧ (run.event n).2 = BootInterrupt.decision (irq n) i
  resume : ∀ n, n+1 < length → (run.event n).1 = i → (run.event n).2 = true →
    Preserves i (post (irq n)) (irq (n+1))
  peer : ∀ n, n+1 < length → Live (run.input n) i → (run.event n).1 ≠ i → Preserves i (irq n) (irq (n+1))

/-- Number of target turns strictly before `n`. -/
def turns (run : BootProgress.Execution length) (i : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => turns run i n + if (run.event n).1 = i then 1 else 0

def Resumed (run : BootProgress.Execution length) (i : Bool) (n : Nat) :=
  ∀ k, k < n → (run.event k).1 = i → (run.event k).2 = true

/-- At most one peer turn per target turn, plus a possible leading peer.
If that slack has been used, the current call must be ours. -/
structure Prefix (run : BootProgress.Execution length) (irq : Nat → XSt) (i : Bool) (n : Nat) : Prop where
  live : Live (run.input n) i
  positive : 0 < budget (irq n) i
  exactDebit : budget (irq n) i + turns run i n = budget (irq 0) i
  quota : Same i (words (irq 0)) (words (irq n))
  elapsed : n ≤ 2 * turns run i n + 1
  due : 2 * turns run i n < n → (run.event n).1 = i

private theorem chain {x y z : XSt} (a : Same i (words x) (words y))
    (b : Same i (words y) (words z)) : Same i (words x) (words z) :=
  ⟨b.1.trans a.1,fun k hk => (b.2 k hk).trans (a.2 k hk)⟩

private theorem output_live {n : Nat} (hn : n < length) (live : Live (run.input n) i)
    (keep : (run.event n).1 = i → (run.event n).2 = true) : Live (run.output n) i := by
  have step := (BootPair.linked.checked.refines (run.safe_input n (by omega))
    (run.enabled n (by omega)) (run.call n (by omega))).1
  unfold Live
  by_cases own : (run.event n).1 = i
  · have store : (run.output n).mem (slot (run.event n).1) =
        BootPair.resume (run.event n).1 (run.event n).2 := step.1.1
    rw [own,keep own] at store
    exact store
  · exact (step.2 i (Ne.symm own)).trans live

def validFrame (x : XSt) :=
  valid (x.m.mem (x.r RSP+48)) (x.m.mem (x.r RSP+40)) (x.m.mem (x.r RSP+16))

/-- First nonresumable target call. Exposes the actual classification and
its exact cause, including early termination on an invalid continuation. -/
structure Stop (run : BootProgress.Execution length) (irq : Nat → XSt) (i : Bool) (n : Nat) : Prop where
  index : n < length
  own : (run.event n).1 = i
  prior : Resumed run i n
  entry : Prefix run irq i n
  timer : Returns (irq n) i (caller (irq n))
  off : BootInterrupt.decision (irq n) i = false
  zero : (post (irq n)).r 2 = 0
  cleared : (run.output n).mem (slot i) = 0
  debit : budget (post (irq n)) i + (turns run i n + 1) = budget (irq 0) i
  cause : turns run i n + 1 = budget (irq 0) i ∨ validFrame (irq n) = false

private theorem first_or_resumed (run : BootProgress.Execution length) (i : Bool) (n : Nat) :
    (∃ k, k < n ∧ Resumed run i k ∧ (run.event k).1 = i ∧ (run.event k).2 = false) ∨
    Resumed run i n := by
  induction n with
  | zero => exact .inr fun k hk => False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rcases ih with ⟨k,hk,p,e,f⟩ | p
    · exact .inl ⟨k,by omega,p,e,f⟩
    by_cases keep : (run.event n).1 = i → (run.event n).2 = true
    · right
      intro k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | lt
      · exact keep
      · exact p k lt
    · simp only [not_imp,Bool.not_eq_true] at keep
      exact .inl ⟨n,by omega,p,keep⟩

namespace Timers
variable (h : Timers run irq i) (pos : 0 < budget (irq 0) i) (fits : budget (irq 0) i < W64)
include h pos fits

/-- Exact prefix accounting, with positivity proved at every resumable
boundary from a single initial word bound. Zero never goes through DECQ. -/
theorem prefix_safe (n : Nat) (hn : n < length) (prior : Resumed run i n) :
    Prefix run irq i n := by
  induction n with
  | zero =>
    exact ⟨run.initial i,pos,by rw [turns,Nat.add_zero],⟨rfl,fun _ _ => rfl⟩,
      Nat.zero_le _,fun bad => False.elim (Nat.not_lt_zero _ bad)⟩
  | succ n ih =>
    have p := ih (by omega) (fun k hk => prior k (by omega))
    have live : Live (run.input (n+1)) i :=
      (run.setup n hn i).trans (output_live (by omega) p.live (prior n (by omega)))
    have count := p.exactDebit
    have bound := p.elapsed
    by_cases own : (run.event n).1 = i
    · obtain ⟨inc,v,link⟩ := h.delivery n (by omega) own
      have keep := prior n (by omega) own
      have carry := h.resume n hn own keep
      obtain ⟨sub,_⟩ := tick inc v p.positive (by omega)
      have ne : budget (irq n) i ≠ 1 := by
        intro eq
        have off := (tick_returns inc v p.positive (by omega) (.inl eq)).2
        rw [link,off] at keep
        contradiction
      have debit : budget (irq (n+1)) i = budget (irq n) i - 1 := carry.debit.trans sub
      have time : turns run i (n+1) = turns run i n + 1 := by rw [turns,ite_eq_left own]
      have := p.positive
      exact ⟨live,by omega,by omega,chain (chain p.quota (accounts inc i)) carry.quota,
        by omega,fun _ => by omega⟩
    · have carry := h.peer n hn p.live own
      have time : turns run i (n+1) = turns run i n := by rw [turns,ite_eq_right own,Nat.add_zero]
      have slack := Nat.le_of_not_lt (fun lt => own (p.due lt))
      exact ⟨live,by rw [carry.debit]; exact p.positive,by rw [carry.debit,time,count],
        chain p.quota carry.quota,by omega,fun _ => run.peer_selected n hn i p.live own⟩

/-- Complete finite-prefix dichotomy. A prefix missing the stop must be
short and cannot have returned the dispatcher's terminal zero. -/
theorem progress :
    (∃ n, n < 2 * budget (irq 0) i ∧ Stop run irq i n) ∨
    (length < 2 * budget (irq 0) i ∧ Resumed run i length ∧
      ∀ n, n < length → (run.output n).mem BootPair.result ≠ 0) := by
  rcases first_or_resumed run i length with ⟨n,inside,prior,own,off⟩ | all
  · left
    have p := h.prefix_safe pos fits n inside prior
    have q := p.exactDebit
    have good := p.positive
    obtain ⟨inc,v,link⟩ := h.delivery n inside own
    have r : Returns (irq n) i (caller (irq n)) := .tick ((routing inc).mpr v)
    have no := link.symm.trans off
    have zero : (post (irq n)).r 2 = 0 := by
      unfold post
      rw [(classified inc r).1,no]; rfl
    have step := (BootPair.linked.checked.refines (run.safe_input n inside)
      (run.enabled n inside) (run.call n inside)).1
    have store : (run.output n).mem (slot (run.event n).1) =
        BootPair.resume (run.event n).1 (run.event n).2 := step.1.1
    rw [own,off] at store
    obtain ⟨sub,reason⟩ := tick inc v good (by omega)
    have elapsed := p.elapsed
    refine ⟨n,by omega,inside,own,prior,p,r,no,zero,store,?_,?_⟩
    · unfold post; omega
    · exact (reason.mp zero).imp_left (fun _ => by omega)
  · right
    refine ⟨?_,all,?_⟩
    · apply Nat.lt_of_not_ge
      intro available
      let n := 2 * budget (irq 0) i - 1
      have last : n < 2 * budget (irq 0) i := by unfold n; omega
      have inside : n < length := by omega
      have p := h.prefix_safe pos fits n inside (fun k hk => all k (by omega))
      have q := p.exactDebit
      have good := p.positive
      have elapsed := p.elapsed
      have endEq : n + 1 = 2 * budget (irq 0) i := by unfold n; omega
      have own := p.due (by omega)
      obtain ⟨inc,v,link⟩ := h.delivery n inside own
      have off := (tick_returns inc v good (by omega) (.inl (by omega))).2
      have yes := all n inside own
      rw [link,off] at yes
      contradiction
    · intro n hn zero
      have p := h.prefix_safe pos fits n hn (fun k hk => all k (by omega))
      have live := output_live hn p.live (all n hn)
      have dead := (run.terminal n hn).mp zero i
      exact (show token i ≠ 0 by cases i <;> decide) (live.symm.trans dead)

/-- Two dispatch calls per initial credit suffice. There is no assumption
that the target is selected, that a stop exists, or that execution continues
past a terminal result. Shorter completed runs are covered by `progress`. -/
theorem bounded (available : 2 * budget (irq 0) i ≤ length) :
    ∃ n, n < 2 * budget (irq 0) i ∧ Stop run irq i n :=
  (h.progress pos fits).resolve_right fun short => Nat.not_lt_of_ge available short.1

end Timers

/-- The initial live quota suffices for retirement at the first stop. Image,
translation and account-word bounds are required at the final IRQ, not
inferred from the scheduler. Peer preservation starts at that IRQ. -/
theorem Stop.retire {n fuel : Nat} {b : ByteArray} (s : Stop run irq i n)
    (h : Timers run irq i) (live : Held (words (irq 0)) i fuel false)
    (gate : PairedImage.accept b) (cert : Receipt.accept b)
    (m : BootTraceSample.Metadata (irq n) i b) (hits : DataHits (irq n) i)
    (fits : Quota.Low.Fits (words (irq n))) (scratch : Nat → Nat) :
    ∃ t w a f z,
      XSteps Scrub.reset 0 (resetEntry (caller (irq n))) 28 t 11283 ∧
      Reset scratch (words (resetEntry (caller (irq n)))) (data i) 1024 w ∧
      Quota.Low.Effect b i .finish (Quota.Low.seed (select w i) i) f a 1 ∧
      Quota.Low.Effect b i .reserve (Quota.Low.reenter i f) z a 0 ∧
      ServiceLifecycle.endService t.m.mem (t.r 3) f z = some i ∧ Held a i fuel true ∧
      Same (!i) (words (irq n)) a ∧ BootQuotaChain.NoReplay a i :=
  (ServiceInterrupts.retire (h.delivery n s.index s.own).1 s.timer s.off gate cert m hits
    (live.move s.entry.quota) fits scratch).2

end FormLang.Architecture.ServicePreempt
