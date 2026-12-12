import FormLang.Sys.Tso
import FormLang.Sys.Tlb

/-!
# M4.7: publish a PTE before remote invalidation

One update epoch. The writer runs a physical store and `mfence` via `Tso.TStep`
(including arbitrary FIFO flushes), starting with any buffer. Any number of
remote readers can translate at any point. They have empty buffers and no
other memory effects. No concurrent page-table writer. We use `Tlb`'s one-level
word table, with `Tso.readB` as the walk view (own forwarding, not another
CPU's buffer). A lookup including any miss and refill is atomic. A full local
`Tlb.execT .fence` invalidates and acknowledges in one event. Unlike that
operation, `Tso`'s mfence does NOT touch any cache. In the ordered protocol
an acknowledgement requires writer retirement. This models ordered delivery
and trusted acknowledgement, not IPI transport or polling code.

Safety only: no fairness, speculative/in-flight walks spanning invalidation,
PCIDs, permissions, accessed/dirty writes, multi-level caches, or proof about
outstanding data accesses or frame reclamation. Inherits `Tso`'s WB word
assumptions. The result concerns translations, not data loaded through them.
-/
namespace FormLang.Sys.TsoPaging
open Isa Tso Tlb

abbrev Cache := Nat → Option Nat
abbrev Mem := Nat → Nat

def view (b : List (Nat × Nat)) (m : Mem) (c : Cache) : TSt :=
  ⟨⟨fun _ => 0, readB b m⟩, c⟩

theorem miss_reads_buffer (pt v : Nat) (b : List (Nat × Nat)) (m : Mem) (c : Cache)
    (h : c v = none) : (xl pt (view b m c) v).1 = readB b m (pt + v) := by
  simp [xl, view, h, walk]

private def store : TOp := .basic (.st 0 1)

/-- Inductive invariant: before the drain completes the PTE store is last
in the queue or already globally visible. -/
inductive Phase (a x : Nat) : Th → Mem → Prop where
  | start {r b m} : r 0 = a → r 1 = x → Phase a x ⟨[store, .mfence], r, b⟩ m
  | queued {r b m} : Phase a x ⟨[.mfence], r, b ++ [(a, x)]⟩ m
  | visible {r m} : m a = x → Phase a x ⟨[.mfence], r, []⟩ m
  | done {r m} : m a = x → Phase a x ⟨[], r, []⟩ m

private theorem advance {a x t m u n} (p : Phase a x t m) (s : TStep t m u n) :
    Phase a x u n := by
  cases p with
  | start ha hx =>
    cases s with
    | flush => exact .start ha hx
    | exec e =>
      simp [store, exec1, ha, hx] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact .queued
  | @queued r b m =>
    cases b with
    | nil =>
      cases s with
      | flush => exact .visible (by simp [upd])
      | exec e => simp [exec1] at e
    | cons w ws =>
      cases w
      cases s with
      | flush => exact .queued
      | exec e => simp [exec1] at e
  | visible h =>
    cases s with
    | exec e =>
      simp [exec1] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact .done h
  | done => cases s

theorem retired_visible {a x t m} (p : Phase a x t m) (h : t.prog = []) :
    m a = x ∧ t.buf = [] := by
  cases p <;> simp_all

abbrev Fleet := Nat → Cache
abbrev Acks := Nat → Prop

def replace (cs : Fleet) (i : Nat) (c : Cache) : Fleet := fun j => if j = i then c else cs j

/-- `ordered = false` relaxes just the delivery guard for the negative control. -/
inductive Run (ordered : Bool) (pt v x : Nat) : Th → Mem → Fleet → Acks → Prop where
  | init {r b m cs} : r 0 = pt + v → r 1 = x →
      Run ordered pt v x ⟨[store, .mfence], r, b⟩ m cs (fun _ => False)
  | writer {t m cs ack u n} : Run ordered pt v x t m cs ack → TStep t m u n →
      Run ordered pt v x u n cs ack
  | lookup {t m cs ack} (i w : Nat) : Run ordered pt v x t m cs ack →
      Run ordered pt v x t m (replace cs i (xl pt (view [] m (cs i)) w).2.1) ack
  | shoot {t m cs ack} (i : Nat) : Run ordered pt v x t m cs ack →
      (ordered = true → t.prog = []) →
      Run ordered pt v x t m (replace cs i (execT pt .fence (view [] m (cs i))).1.tlb)
        (fun j => j = i ∨ ack j)

theorem ordered_invariant {pt v x t m cs ack} (h : Run true pt v x t m cs ack) :
    Phase (pt + v) x t m ∧ ∀ i, ack i → t.prog = [] ∧ Coh pt (view [] m (cs i)) := by
  induction h with
  | init ha hx => exact ⟨.start ha hx, by simp⟩
  | writer _ s ih =>
    refine ⟨advance ih.1 s, ?_⟩
    intro i hi
    have hp := (ih.2 i hi).1
    have hb := (retired_visible ih.1 hp).2
    cases s <;> simp at hp hb
  | lookup i w _ ih =>
    refine ⟨ih.1, ?_⟩
    intro j hj
    obtain ⟨hd, hc⟩ := ih.2 j hj
    refine ⟨hd, ?_⟩
    by_cases e : j = i
    · subst j
      simp only [replace]
      exact coh_fill hc w
    · simpa [replace, e] using hc
  | @shoot t m cs ack i _ guard ih =>
    refine ⟨ih.1, ?_⟩
    intro j hj
    refine ⟨guard rfl, ?_⟩
    by_cases e : j = i
    · subst j
      simp only [replace]
      exact coh_fence pt (view [] m (cs i))
    · simp only [replace, ite_eq_right e]
      exact (ih.2 j (hj.resolve_left e)).2

/-- At every reachable prefix, every acknowledged CPU translates to the new
word, even after arbitrary further translations on any CPU. -/
theorem shootdown_fresh {pt v x t m cs ack i} (h : Run true pt v x t m cs ack)
    (hi : ack i) : (xl pt (view [] m (cs i)) v).1 = x := by
  obtain ⟨p, inv⟩ := ordered_invariant h
  obtain ⟨hd, hc⟩ := inv i hi
  rw [xl_coh hc]
  exact (retired_visible p hd).1

/-! ## Controls: PTE at word 8, virtual word 0, remap 1 to 2. -/
private def regs : Mem := fun i => if i = 0 then 8 else 2
private def old : Mem := fun _ => 1
private def empty : Fleet := fun _ _ => none
private def pending : Th := ⟨[.mfence], regs, [(8, 2)]⟩
private def finished : Th := ⟨[], regs, []⟩

private theorem issued (ordered : Bool) :
    Run ordered 8 0 2 pending old empty (fun _ => False) := by
  have h : Run ordered 8 0 2 ⟨[store, .mfence], regs, []⟩ old empty (fun _ => False) :=
    .init rfl rfl
  exact .writer h (.exec rfl)

private theorem drain {ordered cs ack} (h : Run ordered 8 0 2 pending old cs ack) :
    Run ordered 8 0 2 finished (upd old 8 2) cs ack := by
  have s : TStep pending old ⟨[.mfence], regs, []⟩ (upd old 8 2) := .flush
  exact .writer (.writer h s) (.exec rfl)

/-- A forwarded local walk is not evidence of publication. -/
theorem local_remote_split :
    Run true 8 0 2 pending old empty (fun _ => False) ∧
    (xl 8 (view pending.buf old (empty 0)) 0).1 = 2 ∧
    (xl 8 (view [] old (empty 0)) 0).1 = 1 :=
  ⟨issued true, rfl, rfl⟩

/-- Even after retirement an unacknowledged reader can hit the old entry. -/
theorem mfence_alone_stale :
    ∃ cs, Run true 8 0 2 finished (upd old 8 2) cs (fun _ => False) ∧
      (xl 8 (view [] (upd old 8 2) (cs 0)) 0).1 = 1 :=
  ⟨_, drain (.lookup 0 0 (issued true)), rfl⟩

/-- Invalidate an already populated cache too early, refill before FIFO flush,
then retire. Even the acknowledged CPU is stale under this weakened guard. -/
theorem early_shootdown_stale :
    ∃ cs ack, Run false 8 0 2 finished (upd old 8 2) cs ack ∧ ack 0 ∧
      (xl 8 (view [] (upd old 8 2) (cs 0)) 0).1 = 1 := by
  have h := Run.shoot 0 (.lookup 0 0 (issued false)) (by simp)
  exact ⟨_, _, drain (.lookup 0 0 h), .inl rfl, rfl⟩

/-- Nonvacuity: refill after the ordered acknowledgement is reachable. -/
theorem ordered_refill :
    ∃ cs ack, Run true 8 0 2 finished (upd old 8 2) cs ack ∧ ack 0 ∧ cs 0 0 = some 2 := by
  have h := Run.shoot 0 (drain (.lookup 0 0 (issued true))) (fun _ => rfl)
  exact ⟨_, _, .lookup 0 0 h, .inl rfl, rfl⟩

end FormLang.Sys.TsoPaging
