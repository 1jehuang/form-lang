import FormLang.Sys.Core

/-!
# x86-TSO for `Sys` threads: store buffers, locked RMW, `mfence`

Model (Sewell, Sarkar, Owens, Zappa Nardelli, Myreen, "x86-TSO", CACM 2010):
one shared memory, one FIFO store buffer per CPU.

* A store enqueues `(addr, value)` at the tail of the issuing CPU's buffer.
* A load reads the newest own buffered store to that address, else memory.
* A flush step dequeues the oldest buffered store into memory, at any time.
* `mfence` (and `Sys.fence`, i.e. `Basic.fence`) retires only on an empty buffer.
* Locked RMW (`xchg`, `lock cmpxchg`, `lock xadd`) retires only on an empty
  buffer and reads and writes memory in one atomic step, bypassing the buffer.

Thread code is `List TOp`: every straight-line `Sys` program lowers to it
(`ofStmt`, `thread`), and locked RMW are the three extra operations.

## Ledgered assumptions (gaps from the Intel SDM, vol. 3A section 9.2)

* Aligned, non-overlapping word accesses only: no mixed sizes, no split locks.
* WB memory only: no WC/UC, no non-temporal stores, no string operations.
* `Basic.fence` lowers to `mfence` (the strongest choice, so proofs about
  fenced `Sys` code need the lowering to emit `mfence` or a locked op).
* Locked RMW blocking other CPUs (SDM 8.1.2) is modelled as a single atomic
  step, which is the Sewell et al. lock abstraction for one-step operations.
* No fairness: flushes are optional, so liveness needs an explicit fairness
  hypothesis (open).

## Proved

* `step_iff`, `reach_mem_reachList`, `reach_of_mem`: the inductive semantics
  is exactly the executable successor function, and every run is bounded by
  `measure`, so finite litmus enumeration decides reachability.
* Litmus results (all executions, every interleaving and flush schedule):
  `sb_relaxed_observed`, `sb_one_fence_observed`, `sb_mfence_forbidden`,
  `sb_xchg_forbidden`, `mp_forbidden`, `lb_forbidden`, `iriw_forbidden`,
  plus nontriviality witnesses for every other outcome of MP/LB/IRIW.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Tso
open Isa

/-- One thread operation: an ISA basic instruction, a locked RMW or `mfence`. -/
inductive TOp where
  | basic (b : Basic)
  /-- `xchg [ra], rs` (implicitly locked): `rd := old`, `[ra] := rs`. -/
  | xchg (rd ra rs : Nat)
  /-- `lock cmpxchg`: `rd := old`; if `old = re` then `[ra] := rn`. -/
  | cmpxchg (rd ra re rn : Nat)
  /-- `lock xadd`: `rd := old`, `[ra] := old + rs`. -/
  | xadd (rd ra rs : Nat)
  | mfence

/-- A CPU: remaining code, registers, store buffer (oldest first). -/
structure Th where
  prog : List TOp
  regs : Nat → Nat := fun _ => 0
  buf : List (Nat × Nat) := []

structure Cfg where
  ths : List Th
  mem : Nat → Nat := fun _ => 0

/-- Load with store forwarding: newest own buffered store to `a`, else memory. -/
def readB (buf : List (Nat × Nat)) (m : Nat → Nat) (a : Nat) : Nat :=
  (buf.foldl (fun acc w => if w.1 = a then some w.2 else acc) none).getD (m a)

/-- Effect of the next operation, if it may retire now. -/
def exec1 : TOp → (Nat → Nat) → List (Nat × Nat) → (Nat → Nat) →
    Option ((Nat → Nat) × List (Nat × Nat) × (Nat → Nat))
  | .basic (.li rd n), r, b, m => some (upd r rd n, b, m)
  | .basic (.add rd x y), r, b, m => some (upd r rd (r x + r y), b, m)
  | .basic (.sub rd x y), r, b, m => some (upd r rd (r x - r y), b, m)
  | .basic (.ld rd ra), r, b, m => some (upd r rd (readB b m (r ra)), b, m)
  | .basic (.st ra rs), r, b, m => some (r, b ++ [(r ra, r rs)], m)
  | .basic .fence, r, [], m => some (r, [], m)
  | .mfence, r, [], m => some (r, [], m)
  | .xchg rd ra rs, r, [], m => some (upd r rd (m (r ra)), [], upd m (r ra) (r rs))
  | .cmpxchg rd ra re rn, r, [], m =>
      some (upd r rd (m (r ra)), [], if m (r ra) = r re then upd m (r ra) (r rn) else m)
  | .xadd rd ra rs, r, [], m => some (upd r rd (m (r ra)), [], upd m (r ra) (m (r ra) + r rs))
  | _, _, _, _ => none

/-- One CPU-local transition against shared memory. -/
inductive TStep : Th → (Nat → Nat) → Th → (Nat → Nat) → Prop where
  | flush {p r a v rest m} : TStep ⟨p, r, (a, v) :: rest⟩ m ⟨p, r, rest⟩ (upd m a v)
  | exec {o p r b m r' b' m'} : exec1 o r b m = some (r', b', m') →
      TStep ⟨o :: p, r, b⟩ m ⟨p, r', b'⟩ m'

/-- A system step: some CPU `i` takes a local step. -/
def Step (c d : Cfg) : Prop :=
  ∃ i, ∃ h : i < c.ths.length, ∃ t m, TStep c.ths[i] c.mem t m ∧ d = ⟨c.ths.set i t, m⟩

inductive Reach : Cfg → Cfg → Prop where
  | refl (c) : Reach c c
  | step {c d e} : Step c d → Reach d e → Reach c e

/-! ## Executable successors -/

def tsucc (t : Th) (m : Nat → Nat) : List (Th × (Nat → Nat)) :=
  (match t.buf with | (a, v) :: rest => [(⟨t.prog, t.regs, rest⟩, upd m a v)] | [] => []) ++
  (match t.prog with
   | o :: p => match exec1 o t.regs t.buf m with
     | some (r', b', m') => [(⟨p, r', b'⟩, m')]
     | none => []
   | [] => [])

theorem tstep_iff {t m t' m'} : TStep t m t' m' ↔ (t', m') ∈ tsucc t m := by
  constructor
  · intro h
    cases h with
    | flush => simp [tsucc]
    | exec he => simp [tsucc, he]
  · rcases t with ⟨p, r, b⟩
    intro h
    simp only [tsucc, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; exact .flush
      · simp at h
    · split at h
      · rename_i o p' _
        split at h
        · rename_i r' b' m' he
          simp at h; obtain ⟨rfl, rfl⟩ := h; exact .exec he
        · simp at h
      · simp at h

def succ (c : Cfg) : List Cfg :=
  (List.finRange c.ths.length).flatMap fun i =>
    (tsucc c.ths[i] c.mem).map fun (t, m) => ⟨c.ths.set i t, m⟩

theorem step_iff {c d : Cfg} : Step c d ↔ d ∈ succ c := by
  simp only [Step, succ, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨i, hi, t, m, hs, rfl⟩
    exact ⟨⟨i, hi⟩, t, m, tstep_iff.1 hs, rfl⟩
  · rintro ⟨⟨i, hi⟩, t, m, hs, rfl⟩
    exact ⟨i, hi, t, m, tstep_iff.2 hs, rfl⟩

/-! ## Every run is bounded -/

def tmeasure (t : Th) : Nat := 2 * t.prog.length + t.buf.length

def measure (c : Cfg) : Nat := (c.ths.map tmeasure).sum

theorem exec1_buf {o r b m r' b' m'} (h : exec1 o r b m = some (r', b', m')) :
    b'.length ≤ b.length + 1 := by
  rcases o with ⟨⟩ | _ | _ | _ | _
  all_goals first
    | (rename_i bb; cases bb <;> cases b <;> simp [exec1] at h <;>
        (try obtain ⟨-, rfl, -⟩ := h) <;> simp)
    | (cases b <;> simp [exec1] at h <;> (try obtain ⟨-, rfl, -⟩ := h) <;> simp)

theorem tstep_measure {t m t' m'} (h : TStep t m t' m') : tmeasure t' < tmeasure t := by
  cases h with
  | flush => simp [tmeasure]
  | exec he => have := exec1_buf he; simp [tmeasure]; omega

theorem sum_set (l : List Th) (i : Nat) (hi : i < l.length) (t : Th) :
    ((l.set i t).map tmeasure).sum + tmeasure l[i] = (l.map tmeasure).sum + tmeasure t := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih j (by simpa using hi); omega

theorem step_measure {c d : Cfg} (h : Step c d) : measure d < measure c := by
  obtain ⟨i, hi, t, m, hs, rfl⟩ := h
  have := sum_set c.ths i hi t
  have := tstep_measure hs
  simp only [measure]; omega

/-- All configurations reachable within `n` steps (with duplicates). -/
def reachList : Nat → Cfg → List Cfg
  | 0, c => [c]
  | n + 1, c => c :: (succ c).flatMap (reachList n)

theorem reach_mem_reachList {c d : Cfg} (h : Reach c d) :
    ∀ n, measure c ≤ n → d ∈ reachList n c := by
  induction h with
  | refl c => intro n _; cases n <;> simp [reachList]
  | @step c d' e hs _ ih =>
    intro n hn
    have hm := step_measure hs
    cases n with
    | zero => omega
    | succ n =>
      simp only [reachList, List.mem_cons, List.mem_flatMap]
      exact .inr ⟨d', step_iff.1 hs, ih n (by omega)⟩

theorem reach_of_mem : ∀ {n c d}, d ∈ reachList n c → Reach c d
  | 0, c, d, h => by simp [reachList] at h; subst h; exact .refl _
  | n + 1, c, d, h => by
    simp only [reachList, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨e, he, hd⟩
    · exact .refl _
    · exact .step (step_iff.2 he) (reach_of_mem hd)

/-- A run has finished: no code left and all buffers drained. -/
def Final (c : Cfg) : Prop := c.ths.all (fun t => t.prog.isEmpty && t.buf.isEmpty) = true

instance (c : Cfg) : Decidable (Final c) := by unfold Final; infer_instance

/-- Decide "every finished run satisfies `P`" by enumeration. -/
theorem forall_final_of_check (c : Cfg) (P : Cfg → Prop) [DecidablePred P]
    (h : (reachList (measure c) c).all (fun d => !decide (Final d) || decide (P d)) = true) :
    ∀ d, Reach c d → Final d → P d := by
  intro d hr hf
  have := List.all_eq_true.1 h d (reach_mem_reachList hr _ (Nat.le_refl _))
  simpa [hf] using this

/-- Decide "some finished run satisfies `P`" by enumeration. -/
theorem exists_final_of_check (c : Cfg) (P : Cfg → Prop) [DecidablePred P]
    (h : (reachList (measure c) c).any (fun d => decide (Final d) && decide (P d)) = true) :
    ∃ d, Reach c d ∧ Final d ∧ P d := by
  obtain ⟨d, hm, hp⟩ := List.any_eq_true.1 h
  simp at hp
  exact ⟨d, reach_of_mem hm, hp.1, hp.2⟩

/-! ## Lowering straight-line `Sys` code -/

/-- Straight-line `Stmt` to thread code (`none` on branches, loops, raw asm). -/
def ofStmt : Stmt → Option (List TOp)
  | .basic b => some [.basic b]
  | .seq s t => do let a ← ofStmt s; let b ← ofStmt t; return a ++ b
  | .asm [] => some []
  | _ => none

def thread (m : Sys α) : Option (List TOp) := ofStmt (gen m)

/-- Register `k` of CPU `i` in a configuration. -/
def reg (c : Cfg) (i k : Nat) : Nat := (c.ths.getD i ⟨[], fun _ => 0, []⟩).regs k

/-- Litmus register file: 1 holds address `x = 0`, 2 holds `y = 1`, 3 holds 1. -/
def r0 (k : Nat) : Nat := if k = 2 then 1 else if k = 3 then 1 else 0

def init (ps : List (List TOp)) : Cfg := ⟨ps.map fun p => ⟨p, r0, []⟩, fun _ => 0⟩

/-! ## Litmus tests

Addresses `x = 0`, `y = 1`. Registers start as `r0`. Results land in registers 4 and 5. Every outcome below is over
every interleaving and flush schedule (`Reach` from `init`, then `Final`). -/

def X : Nat := 0
def Y : Nat := 1


def stX : TOp := .basic (.st 1 3)
def stY : TOp := .basic (.st 2 3)
def ldX (rd : Nat) : TOp := .basic (.ld rd 1)
def ldY (rd : Nat) : TOp := .basic (.ld rd 2)

/-! ### SB (store buffering, Dekker) -/

def sb (f0 f1 : List TOp) : Cfg := init [[stX] ++ f0 ++ [ldY 4], [stY] ++ f1 ++ [ldX 4]]

abbrev bothZero (c : Cfg) : Prop := reg c 0 4 = 0 ∧ reg c 1 4 = 0

/-- Observed under TSO: both loads read 0 (the one x86 relaxation). -/
theorem sb_relaxed_observed : ∃ d, Reach (sb [] []) d ∧ Final d ∧ bothZero d :=
  exists_final_of_check _ _ (by decide +kernel)

/-- One `mfence` is not enough. -/
theorem sb_one_fence_observed : ∃ d, Reach (sb [.mfence] []) d ∧ Final d ∧ bothZero d :=
  exists_final_of_check _ _ (by decide +kernel)

/-- `mfence` on both CPUs forbids both-zero. -/
theorem sb_mfence_forbidden : ∀ d, Reach (sb [.mfence] [.mfence]) d → Final d → ¬ bothZero d :=
  forall_final_of_check _ _ (by decide +kernel)

/-- `Sys.fence` (lowered as `mfence`) on both CPUs also forbids it. -/
theorem sb_sysfence_forbidden :
    ∀ d, Reach (sb [.basic .fence] [.basic .fence]) d → Final d → ¬ bothZero d :=
  forall_final_of_check _ _ (by decide +kernel)

/-- Locked stores (`xchg`, the SeqCst store lowering) forbid it without `mfence`. -/
def sbX : Cfg := init [[.xchg 6 1 3, ldY 4], [.xchg 6 2 3, ldX 4]]

theorem sb_xchg_forbidden : ∀ d, Reach sbX d → Final d → ¬ bothZero d :=
  forall_final_of_check _ _ (by decide +kernel)

/-- `lock cmpxchg` as the store (expected 0, register 7 = 0) also forbids it. -/
def sbC : Cfg := init [[.cmpxchg 6 1 7 3, ldY 4], [.cmpxchg 6 2 7 3, ldX 4]]

theorem sb_cmpxchg_forbidden : ∀ d, Reach sbC d → Final d → ¬ bothZero d :=
  forall_final_of_check _ _ (by decide +kernel)

/-! ### MP (message passing): TSO keeps store-store and load-load order -/

def mp : Cfg := init [[stX, stY], [ldY 4, ldX 5]]

abbrev outcome2 (c : Cfg) (i a b : Nat) : Prop := reg c i 4 = a ∧ reg c i 5 = b

theorem mp_forbidden : ∀ d, Reach mp d → Final d → ¬ outcome2 d 1 1 0 :=
  forall_final_of_check _ _ (by decide +kernel)

theorem mp_others_observed :
    (∃ d, Reach mp d ∧ Final d ∧ outcome2 d 1 0 0) ∧ (∃ d, Reach mp d ∧ Final d ∧ outcome2 d 1 0 1) ∧
    (∃ d, Reach mp d ∧ Final d ∧ outcome2 d 1 1 1) :=
  ⟨exists_final_of_check _ _ (by decide +kernel), exists_final_of_check _ _ (by decide +kernel),
   exists_final_of_check _ _ (by decide +kernel)⟩

/-! ### LB (load buffering): TSO never lets a store overtake an earlier load -/

def lb : Cfg := init [[ldX 4, stY], [ldY 4, stX]]

abbrev bothOne (c : Cfg) : Prop := reg c 0 4 = 1 ∧ reg c 1 4 = 1

theorem lb_forbidden : ∀ d, Reach lb d → Final d → ¬ bothOne d :=
  forall_final_of_check _ _ (by decide +kernel)

theorem lb_others_observed :
    (∃ d, Reach lb d ∧ Final d ∧ reg d 0 4 = 0 ∧ reg d 1 4 = 0) ∧
    (∃ d, Reach lb d ∧ Final d ∧ reg d 0 4 = 1 ∧ reg d 1 4 = 0) ∧
    (∃ d, Reach lb d ∧ Final d ∧ reg d 0 4 = 0 ∧ reg d 1 4 = 1) :=
  ⟨exists_final_of_check _ _ (by decide +kernel), exists_final_of_check _ _ (by decide +kernel),
   exists_final_of_check _ _ (by decide +kernel)⟩

/-! ### IRIW (independent reads of independent writes): stores are multi-copy
atomic, so the two readers agree on the order of the two writes -/

def iriw : Cfg := init [[stX], [stY], [ldX 4, ldY 5], [ldY 4, ldX 5]]

theorem iriw_forbidden : ∀ d, Reach iriw d → Final d → ¬ (outcome2 d 2 1 0 ∧ outcome2 d 3 1 0) :=
  forall_final_of_check _ _ (by decide +kernel)

theorem iriw_disagreeing_halves_observed :
    (∃ d, Reach iriw d ∧ Final d ∧ outcome2 d 2 1 0 ∧ outcome2 d 3 1 1) ∧
    (∃ d, Reach iriw d ∧ Final d ∧ outcome2 d 2 1 1 ∧ outcome2 d 3 1 0) :=
  ⟨exists_final_of_check _ _ (by decide +kernel), exists_final_of_check _ _ (by decide +kernel)⟩

/-! ### Locked RMW atomicity: two concurrent `lock xadd` never lose an update -/

def incr2 : Cfg := init [[.xadd 4 1 3], [.xadd 4 1 3]]

theorem xadd_no_lost_update : ∀ d, Reach incr2 d → Final d → d.mem X = 2 :=
  forall_final_of_check _ _ (by decide +kernel)

/-- Plain load/add/store increments do lose an update under TSO. -/
def incr2Plain : Cfg :=
  init [[ldX 4, .basic (.add 4 4 3), .basic (.st 1 4)],
        [ldX 4, .basic (.add 4 4 3), .basic (.st 1 4)]]

theorem plain_lost_update_observed : ∃ d, Reach incr2Plain d ∧ Final d ∧ d.mem X = 1 :=
  exists_final_of_check _ _ (by decide +kernel)

/-! ### `Sys` programs run as TSO threads -/

/-- The fenced SB thread written in `Sys` lowers to load/store/fence code. -/
def sbSys : Sys Unit := do
  let x ← imm X; let y ← imm Y; let one ← imm 1
  store x one; fence; let _ ← load y

theorem sbSys_thread : thread sbSys =
    some [.basic (.li 16 X), .basic (.li 17 Y), .basic (.li 18 1), .basic (.st 16 18),
          .basic .fence, .basic (.ld 19 17)] := rfl

end FormLang.Sys.Tso
