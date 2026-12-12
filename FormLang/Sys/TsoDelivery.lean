import FormLang.Sys.TsoIpi

/-!
# BSP resched delivery through `tasks::pick` (rust-kernel 5f8feb9a638e)

One `RunQueue::wake` of a fresh BSP-only session root by an AP under SCHED,
after CPU 0 picked None. Project ready onto the sole BSP-eligible task (X),
lock onto address 2. No other lock contenders, removals, eligibility changes,
expiry, teardown or new eligible work. `kicked_cleared` covers the stale-bit
handoff up to the waker's successful CAS and kick guard. The independent
ready/lock projection below allows publication both before and after ISR
entry. IF=0 through `unlocked` until the indivisible sti/hlt boundary; BSP
already halted or about to halt, armed deadline path, no other waking IRQ
(including the backstop timer). No inference that the timer is masked.

Explicit platform contract: faithful code/control and TsoIpi WB assumptions,
registered online CPU 0, stable unique physical APIC ID (nonbroadcast 8-bit in xAPIC,
nonbroadcast 32-bit in x2APIC), valid base, installed interrupt gate, serialized ICR access,
no loss or misrouting, IRR retains F4 until accepted, priority permits it,
Ring 0 trap and CLI restore the idle continuation. Privileged operations are
not WB accesses. Fair opportunities below include finite nonprojected work
(including charge returning, ISR stores draining, lock retries and timer
restore), not a cycle bound. Accounting, Rust compilation, AP dispatch and
return to userspace are outside the claim. `scripts/check-tso-delivery.py`
exercises production sources; correspondence is manual, not verified lowering.
-/
namespace FormLang.Sys.Tso.Delivery
open Isa Ipi

/-- `tlb::send_vector` and `lapic::send_ipi_with`, physical fixed delivery. -/
inductive Write where
  | mmio (addr data : Nat)
  | msr (addr data : Nat)
  deriving DecidableEq

def icr (x2 : Bool) (base id : Nat) : List Write :=
  let low := 0x4000 ||| 0xF4
  if x2 then [.msr 0x830 (id * 2^32 + low)]
  else [.mmio (base + 0x310) (id * 2^24), .mmio (base + 0x300) low]

def decode (base : Nat) : List Write → Option (Nat × Nat)
  | [.msr 0x830 v] => some (v / 2^32, v % 2^32)
  | [.mmio a hi, .mmio b lo] =>
    if a = base + 0x310 ∧ b = base + 0x300 then some (hi / 2^24, lo) else none
  | _ => none

theorem fixed_resched (x2 base id) : decode base (icr x2 base id) = some (id, 0x40F4) := by
  cases x2 <;> simp [icr, decode] <;> omega

/-- Independent service opportunities. An opportunity with no work stutters. -/
inductive Event where
  | sender | flush | fabric | interrupt | bsp | other
  deriving DecidableEq

def Fair (e : Nat → Event) := ∀ a, a ≠ Event.other → ∀ n, ∃ k ≥ n, e k = a

/-- AP has enqueued; release may retire before or after X drains. -/
inductive Pub where
  | buffered | visible | releasing | draining | free
  deriving DecidableEq

def publish : Pub → Event → Pub
  | .buffered, .sender => .releasing
  | .visible, .sender => .draining
  | .buffered, .flush => .visible
  | .releasing, .flush => .draining
  | .draining, .flush => .free
  | p, _ => p

def mem (p : Pub) (a : Nat) : Nat :=
  if a = 2 then (if p = .free then 0 else 1)
  else if a = X && (p == .visible || p == .draining || p == .free) then 1 else 0

def ap (p : Pub) : Th :=
  let r := upd r0 8 2
  match p with
  | .buffered => ⟨[unlock], r, [(X,1)]⟩
  | .visible => ⟨[unlock], r, []⟩
  | .releasing => ⟨[], r, [(X,1),(2,0)]⟩
  | .draining => ⟨[], r, [(2,0)]⟩
  | .free => ⟨[], r, []⟩

theorem enqueue_tso : TStep ⟨[stX, unlock], upd r0 8 2, []⟩ (mem .buffered)
    (ap .buffered) (mem .buffered) := .exec rfl

private theorem flush_eq {m m' : Nat → Nat} {p r a v rest} (h : m' = upd m a v) :
    TStep ⟨p,r,(a,v)::rest⟩ m ⟨p,r,rest⟩ m' := h.symm ▸ TStep.flush

theorem publication_tso (p a) (h : publish p a ≠ p) :
    TStep (ap p) (mem p) (ap (publish p a)) (mem (publish p a)) := by
  cases p <;> cases a <;> try contradiction
  all_goals try exact .exec rfl
  all_goals
    apply flush_eq
    funext i
    by_cases hi : i = 2 <;> by_cases hx : i = X <;> simp_all [publish, mem, upd, X]

/-- Retry succeeds exactly on publication. Failed CAS attempts can stutter. -/
def old (p : Pub) : Nat :=
  match exec1 (.cmpxchg 4 8 7 3) (upd r0 8 2) [] (mem p) with
  | some (r, _, _) => r 4
  | none => 1

/-- Replay the successful retry, kicked clear, and first eligible test on
    the *same* publication snapshot. No read through a failed lock. -/
def ready (p : Pub) : Nat := Id.run do
  let some (r, b, m) := exec1 (.cmpxchg 4 8 7 3) (upd r0 8 2) [] (mem p) | return 0
  if r 4 ≠ 0 then return 0
  let some (t, q, n) := exec1 clearKick r b m | return 0
  let some (u, _, _) := exec1 (ldX 5) t q n | return 0
  return u 5

theorem repick (p) : ready p = 1 ↔ p = .free := by cases p <;> decide +kernel

theorem retry (p) : old p = 0 ↔ p = .free := by cases p <;> decide +kernel

/-- F4 in flight, in IRR, in service, then `unlocked` guard drop and loop.
    NEED_RESCHED does not gate the retry. The handler never schedules. -/
inductive Pc where
  | masked | halted | latched | pending | handler | eoi | iret | cli | retryLock | pick | running
  deriving DecidableEq

def advance : Pc → Pub → Event → Pc
  | .masked, _, .bsp => .halted
  | .masked, _, .fabric => .latched
  | .latched, _, .bsp => .pending
  | .halted, _, .fabric => .pending
  | .pending, _, .interrupt => .handler
  | .handler, _, .bsp => .eoi
  | .eoi, _, .bsp => .iret
  | .iret, _, .bsp => .cli
  | .cli, _, .bsp => .retryLock
  | .retryLock, p, .bsp => if old p = 0 then .pick else .retryLock
  | .pick, p, .bsp => if ready p = 1 then .running else .pick
  | pc, _, _ => pc

abbrev State := Pc × Pub

def tick (s : State) (a : Event) : State := (advance s.1 s.2 a, publish s.2 a)

def rank (s : State) : Nat :=
  let cpu := match s.1 with
    | .masked => 9 | .halted | .latched => 8 | .pending => 7 | .handler => 6
    | .eoi => 5 | .iret => 4 | .cli => 3 | .retryLock => 2 | .pick => 1 | .running => 0
  cpu + match s.2 with
    | .buffered => 3 | .visible | .releasing => 2 | .draining => 1 | .free => 0

private theorem decreases (s a) : tick s a = s ∨ rank (tick s a) < rank s := by
  obtain ⟨pc,p⟩ := s
  cases pc <;> cases p <;> cases a <;> decide +kernel

private def demand (s : State) : Event :=
  match s.2 with
  | .buffered | .visible => .sender
  | .releasing | .draining => .flush
  | .free => match s.1 with
    | .halted => .fabric
    | .pending => .interrupt
    | _ => .bsp

private theorem enabled (s : State) : demand s ≠ .other ∧
    (s.1 = .running ∨ tick s (demand s) ≠ s) := by
  obtain ⟨pc,p⟩ := s
  cases pc <;> cases p <;> decide +kernel

/-- A missing or misdirected command cannot advance the fabric. -/
def route (base id : Nat) (writes : List Write) (a : Event) :=
  if a = .fabric ∧ decode base writes ≠ some (id, 0x40F4) then .other else a

def trace (init : State) (e : Nat → Event) : Nat → State
  | 0 => init
  | n+1 => tick (trace init e n) (e n)

/-- An arbitrary finite number of irrelevant steps or lost opportunities
    is permitted. Fairness rules out the constant unfinished suffix. -/
theorem progress {e : Nat → Event} (fair : Fair e) (init : State) :
    ∃ n, (trace init e n).1 = .running := by
  let f := trace init e
  suffices ∀ r n, rank (f n) = r → ∃ k, (f k).1 = .running from this _ 0 rfl
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro n hr
    obtain ⟨ha, done | moves⟩ := enabled (f n)
    · exact ⟨n, done⟩
    obtain ⟨k, hk, he⟩ := fair _ ha n
    by_cases drop : ∃ j, rank (f j) < r
    · obtain ⟨j, hj⟩ := drop
      exact ih _ hj j rfl
    have same : ∀ i ≥ n, f i = f n := by
      intro i hi
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
      clear hi
      induction i with
      | zero => rfl
      | succ j eq =>
        let i := n + j
        change tick (f i) (e i) = f n
        rw [eq]
        rcases decreases (f n) (e i) with h | h
        · exact h
        · exact False.elim (drop ⟨i+1, by change rank (tick (f i) (e i)) < r; rwa [eq, ← hr]⟩)
    have h := same (k+1) (by omega)
    change tick (f k) (e k) = f n at h
    rw [same k hk, he] at h
    exact False.elim (moves h)

private def asleep : Pc → Bool
  | .masked | .halted | .latched | .pending => true
  | _ => false

private theorem entry (s a) : asleep s.1 = true → asleep (tick s a).1 = true ∨
    (s.1 = .pending ∧ a = .interrupt ∧ (tick s a).1 = .handler) := by
  obtain ⟨pc,p⟩ := s
  cases pc <;> cases a <;> simp [tick, advance, asleep]

/-- Delivery is a real transition in this trace, not merely a successful
    pick that could have been caused by an unrelated timer. -/
def Delivered (f : Nat → State) (e : Nat → Event) : Prop :=
  ∃ i j, i+1 < j ∧ (f i).1 = .pending ∧ e i = .interrupt ∧
    (f (i+1)).1 = .handler ∧ (f j).1 = .running

theorem delivered {e : Nat → Event} (fair : Fair e) (init : State)
    (idle : asleep init.1 = true) : Delivered (trace init e) e := by
  let f := trace init e
  have seen (n) : asleep (f n).1 = true ∨ ∃ i < n, (f i).1 = .pending ∧
      e i = .interrupt ∧ (f (i+1)).1 = .handler := by
    induction n with
    | zero => exact .inl idle
    | succ n ih =>
      rcases ih with h | ⟨i,hi,h⟩
      · rcases entry (f n) (e n) h with h' | h'
        · exact .inl h'
        · exact .inr ⟨n, Nat.lt_succ_self _, h'⟩
      · exact .inr ⟨i, by omega, h⟩
  obtain ⟨j, hj⟩ := progress fair init
  change (f j).1 = .running at hj
  rcases seen j with h | ⟨i, hi, hp, ha, hh⟩
  · rw [hj] at h; contradiction
  · have : i+1 ≠ j := by intro eq; rw [eq, hj] at hh; contradiction
    exact ⟨i, j, by omega, hp, ha, hh, hj⟩

/-- Guard result from the actual successful TSO handoff, not an assumed
    `send=true`. Kicker installed, remote AP, online BSP, allowed root. -/
def command (d : Cfg) (online limit me : Nat) (idle allowed : Nat → Bool)
    (x2 : Bool) (base id : Nat) : List Write :=
  -- Later candidates cannot change a successful match on index 0.
  let kicked := fun i : Nat => decide (i = 0 ∧ reg d 1 5 ≠ 0)
  if target online limit me idle kicked allowed = some 0 then icr x2 base id else []

theorem idle_resched_progress {d : Cfg}
    (reach : Reach (handoff [clearKick, unlock] [ldY 5, stY] 1) d)
    (fin : Final d) (won : reg d 1 4 = 0)
    {online limit me : Nat} {idle allowed : Nat → Bool}
    (ho : 0 < online) (hl : 0 < limit) (hm : me ≠ 0)
    (hi : idle 0 = true) (ha : allowed 0 = true)
    (x2 : Bool) (base id : Nat) (halted visible : Bool)
    {e : Nat → Event} (fair : Fair e) :
    let writes := command d online limit me idle allowed x2 base id
    let init : State := (if halted then .halted else .masked, if visible then .visible else .buffered)
    decode base writes = some (id, 0x40F4) ∧
      Delivered (trace init (route base id writes ∘ e)) e := by
  have cleared := (kicked_cleared d reach fin won).1
  have guard := remote_bsp (kicked := fun i => decide (i = 0 ∧ reg d 1 5 ≠ 0)) ho hl hm hi
    (by simp [cleared]) ha
  dsimp only [command]
  rw [ite_eq_left guard, fixed_resched]
  have routes : route base id (icr x2 base id) ∘ e = e := by
    funext i; simp [route, fixed_resched]
  rw [routes]
  exact ⟨rfl, delivered fair _ (by cases halted <;> rfl)⟩

/-- Both scheduling hypotheses have witnesses, independently of delivery. -/
theorem nonvacuous : (∃ d, Reach (handoff [clearKick, unlock] [ldY 5, stY] 1) d ∧
    Final d ∧ reg d 1 4 = 0) ∧ ∃ e, Fair e := by
  refine ⟨exists_final_of_check _ _ (by decide +kernel), fun n => match n % 5 with
    | 0 => .sender | 1 => .flush | 2 => .fabric | 3 => .interrupt | _ => .bsp, ?_⟩
  intro a ha n
  cases a with
  | sender => exact ⟨5*n, by omega, by simp⟩
  | flush => exact ⟨5*n+1, by omega, by simp [Nat.add_mod]⟩
  | fabric => exact ⟨5*n+2, by omega, by simp [Nat.add_mod]⟩
  | interrupt => exact ⟨5*n+3, by omega, by simp [Nat.add_mod]⟩
  | bsp => exact ⟨5*n+4, by omega, by simp [Nat.add_mod]⟩
  | other => contradiction

/-- No acceptance fairness: even a pending kick and a free lock need not
    make progress. No ICR: even fair opportunities cannot wake HLT. -/
theorem no_accept (e : Nat → Event) (h : ∀ n, e n ≠ .interrupt) (n) :
    trace (.pending, .free) e n = (.pending, .free) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace, ih]
    have := h n
    cases he : e n <;> first | rfl | contradiction

theorem missing_send (base id : Nat) (e : Nat → Event) (n) :
    trace (.halted, .free) (route base id [] ∘ e) n = (.halted, .free) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trace, ih, Function.comp_apply]
    cases e n <;> rfl

end FormLang.Sys.Tso.Delivery
