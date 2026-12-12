import FormLang.Sys.Tso

/-!
# M4.5: framekernel spinlock, including buffered publication

Manual correspondence to `../rust-kernel` 9b2fada2b82a, `crates/hal/src/`:
* `spinlock_plan.rs`: INIT_VALUE, ACQUIRE_EXPECT and RELEASE_VALUE are 0,
  ACQUIRE_NEW is 1. `Pc` and the non-Held/Held enabling conditions are its
  Idle/Held/Window protocol, not an assumption of unique ownership.
* `spinlock.rs`: lock's weak and try_lock's strong Acquire/Relaxed CAS use
  locked cmpxchg. Failure preserves pc, including Window. Weak spurious
  failure is zero steps (not a failing x86 instruction on a free word).
  Drop and unlocked's opening Release store use ordinary st, respectively
  to Idle and Window. Reacquire::drop uses the same CAS from Window, also
  on unwind. As in the plan we track access permission, not guard identity.
* TSO differs from the instantaneous Verus next: release relinquishes access
  at enqueue, frees the physical word at flush. Until then even a nonspurious
  competitor can fail. No fairness, termination or immediate success claim.

Projection assumptions: a finite arbitrary CPU list, initially empty buffers,
lock X and one representative protected cell Y (distinct WB locations under
Tso's assumptions, abstracting AtomicBool width). Only guard accesses to Y.
Straight-line paths chosen according to CAS results, registers supplied by
caller, arbitrary stores of register values. Local computation, retry control,
spin_loop, contended_spin, lock_cost, IRQs and unrelated traffic omitted,
assuming no interference with these locations or reordering of these accesses.
No proof of erasure, Rust lifetimes, compiler lowering, C11 or panic behavior.
`Run` filters real TSO runs by local protocol only. `value` records the last
issued data store, not necessarily memory. No final-state or retry bound.
-/

namespace FormLang.Sys.Tso.Spin
open Isa

inductive Pc where | idle | held | window deriving DecidableEq
abbrev Buf := List (Nat × Nat)
abbrev Mem := Nat → Nat

/-- One projected instruction or flush. Registers need only satisfy the
operand constraints at issue. The result register of CAS contains the old word. -/
inductive Act : Th → Mem → Pc → Nat → Th → Mem → Pc → Nat → Prop where
  | cas {p r m q v d a e n} : q ≠ .held → r a = X → r e = 0 → r n = 1 →
      Act ⟨.cmpxchg d a e n :: p, r, []⟩ m q v
        ⟨p, upd r d (m X), []⟩ (if m X = 0 then upd m X 1 else m)
        (if m X = 0 then .held else q) v
  | release {p r m b q v a s} : q ≠ .held → r a = X → r s = 0 →
      Act ⟨.basic (.st a s) :: p, r, b⟩ m .held v ⟨p, r, b ++ [(X,0)]⟩ m q v
  | write {p r m b v a s} : r a = Y →
      Act ⟨.basic (.st a s) :: p, r, b⟩ m .held v ⟨p, r, b ++ [(Y,r s)]⟩ m .held (r s)
  | read {p r m b v a d} : r a = Y →
      Act ⟨.basic (.ld d a) :: p, r, b⟩ m .held v
        ⟨p, upd r d (readB b m Y), b⟩ m .held v
  | flush {p r m b q v a w} :
      Act ⟨p, r, (a,w)::b⟩ m q v ⟨p, r, b⟩ (upd m a w) q v

theorem Act.tstep {t m q v u n z w} (h : Act t m q v u n z w) : TStep t m u n := by
  cases h with
  | flush => exact .flush
  | _ => apply TStep.exec; simp_all [exec1]

structure State where
  hw : Cfg
  pc : Nat → Pc
  value : Nat

def buf (c : Cfg) (i : Nat) : Buf := (c.ths[i]?.map Th.buf).getD []

def advance (s : State) (i : Nat) (t : Th) (m : Mem) (q : Pc) (v : Nat) : State :=
  ⟨⟨s.hw.ths.set i t, m⟩, fun j => if i = j then q else s.pc j, v⟩

inductive Move (s : State) : State → Prop where
  | cpu {i t m q v} (hi : i < s.hw.ths.length)
      (h : Act s.hw.ths[i] s.hw.mem (s.pc i) s.value t m q v) :
      Move s (advance s i t m q v)

inductive Run : State → State → Prop where
  | refl (s) : Run s s
  | step {s t u} : Move s t → Run t u → Run s u

theorem Run.reach {s t} (h : Run s t) : Reach s.hw t.hw := by
  induction h with
  | refl => exact .refl _
  | step a _ ih =>
    cases a with
    | cpu hi ha => exact .step ⟨_, hi, _, _, ha.tstep, rfl⟩ ih

def Quiet (q : Pc) (b : Buf) := q ≠ .held ∧ b = []

def Data (b : Buf) := ∀ x ∈ b, x.1 = Y

/-- The unique token is either usable or in flight at the FIFO tail. -/
def Busy (q : Pc) (b : Buf) (m : Mem) (v : Nat) :=
  readB b m Y = v ∧
  ((q = .held ∧ Data b) ∨ (q ≠ .held ∧ ∃ l, Data l ∧ b = l ++ [(X,0)]))

def Inv (s : State) :=
  (s.hw.mem X = 0 ∧ s.hw.mem Y = s.value ∧ ∀ i, Quiet (s.pc i) (buf s.hw i)) ∨
  (s.hw.mem X = 1 ∧ ∃ i, Busy (s.pc i) (buf s.hw i) s.hw.mem s.value ∧
    ∀ j, i ≠ j → Quiet (s.pc j) (buf s.hw j))

private theorem forward (b : Buf) (m : Mem) (w : Nat) :
    readB ((Y,w)::b) m Y = readB b (upd m Y w) Y := by
  let f := fun (acc : Option Nat) (x : Nat × Nat) => if x.1 = Y then some x.2 else acc
  have aux : ∀ a c : Option Nat, a.getD (m Y) = c.getD w →
      (b.foldl f a).getD (m Y) = (b.foldl f c).getD w := by
    induction b with
    | nil => exact fun _ _ h => h
    | cons x b ih =>
      intro a c h
      apply ih
      unfold f
      split <;> simp_all
  simpa [readB, upd, f] using aux (some w) none rfl

private theorem busy_step {t m q v u n z w} (h : Act t m q v u n z w)
    (lock : m X = 1) (hb : Busy q t.buf m v) :
    (n X = 1 ∧ Busy z u.buf n w) ∨ (n X = 0 ∧ n Y = w ∧ Quiet z u.buf) := by
  obtain ⟨hv, hs⟩ := hb
  cases h with
  | cas => simp_all
  | release hn _ _ =>
    left
    refine ⟨lock, ?_, .inr ⟨hn, _, ?_, rfl⟩⟩
    · simpa [readB, List.foldl_append, X, Y] using hv
    · simpa using hs
  | write =>
    left
    refine ⟨lock, ?_, .inl ⟨rfl, ?_⟩⟩
    · simp [readB, List.foldl_append]
    · simp [Data] at hs ⊢; grind
  | read => exact .inl ⟨lock, hv, hs⟩
  | @flush p r m b q v a w =>
    simp only at hs hv
    rcases hs with ⟨rfl, hd⟩ | ⟨hq, l, hd, he⟩
    · simp [Data] at hd
      obtain ⟨rfl, hd⟩ := hd
      exact .inl ⟨by simpa [upd, X, Y] using lock, (forward ..).symm.trans hv, .inl ⟨rfl, by simpa [Data] using hd⟩⟩
    · cases l with
      | nil =>
        simp at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        exact .inr ⟨by simp [upd], by simpa [readB, upd, X, Y] using hv, hq, rfl⟩
      | cons x l =>
        simp at he
        obtain ⟨rfl, rfl⟩ := he
        simp [Data] at hd
        obtain ⟨rfl, hd⟩ := hd
        exact .inl ⟨by simpa [upd, X, Y] using lock, (forward ..).symm.trans hv,
          .inr ⟨hq, l, by simpa [Data] using hd, rfl⟩⟩

theorem failed_cas_noop {t m q v u n z w} (h : Act t m q v u n z w)
    (hq : Quiet q t.buf) (lock : m X ≠ 0) : n = m ∧ z = q ∧ w = v ∧ u.buf = [] := by
  cases h <;> simp_all [Quiet]

/-- After the unlock flush, the next retiring attempt acquires with the
published payload. A quiet CPU can only issue a CAS in this projection. -/
theorem free_acquire {t m q v u n z w} (h : Act t m q v u n z w)
    (hq : Quiet q t.buf) (lock : m X = 0) (pub : m Y = v) :
    n X = 1 ∧ z = .held ∧ Busy z u.buf n w := by
  cases h <;> simp_all [Quiet, Busy, Data, readB, upd, X, Y]

private theorem maintain {s : State} {i t m q v} (hi : i < s.hw.ths.length)
    (h : Act s.hw.ths[i] s.hw.mem (s.pc i) s.value t m q v) (hs : Inv s) :
    Inv (advance s i t m q v) := by
  let d := advance s i t m q v
  have orig : buf s.hw i = s.hw.ths[i].buf := by simp [buf, hi]
  have here : buf d.hw i = t.buf := by simp [d, advance, buf, hi]
  have pc : d.pc i = q := by simp [d, advance]
  have other (j) (ne : i ≠ j) : buf d.hw j = buf s.hw j ∧ d.pc j = s.pc j := by
    simp [d, advance, buf, List.getElem?_set_ne ne, ne]
  have keep (j) (ne : i ≠ j) (a : Quiet (s.pc j) (buf s.hw j)) : Quiet (d.pc j) (buf d.hw j) := by
    rw [(other j ne).1, (other j ne).2]; exact a
  change Inv d
  rcases hs with ⟨lock, pub, all⟩ | ⟨lock, k, busy, rest⟩
  · obtain ⟨hl, -, hb⟩ := free_acquire h (orig ▸ all i) lock pub
    exact .inr ⟨hl, i, by rw [pc, here]; exact hb, fun j ne => keep j ne (all j)⟩
  · by_cases e : k = i
    · subst k
      rw [orig] at busy
      rcases busy_step h lock busy with ⟨hl, hb⟩ | ⟨hl, hp, hq⟩
      · exact .inr ⟨hl, i, by rw [pc, here]; exact hb, fun j ne => keep j ne (rest j ne)⟩
      · refine .inl ⟨hl, hp, fun j => ?_⟩
        by_cases ne : i = j
        · subst j; rw [pc, here]; exact hq
        · exact keep j ne (rest j ne)
    · obtain ⟨rfl, rfl, rfl, empty⟩ := failed_cas_noop h (orig ▸ rest i e) (by omega)
      refine .inr ⟨lock, k, ?_, fun j ne => ?_⟩
      · rw [(other k (Ne.symm e)).1, (other k (Ne.symm e)).2]; exact busy
      · by_cases he : i = j
        · subst j; rw [pc, here]; exact ⟨(rest i e).1, empty⟩
        · exact keep j he (rest j ne)

theorem step_inv {s t} (hs : Inv s) (h : Move s t) : Inv t := by
  cases h with | cpu hi ha => exact maintain hi ha hs

theorem trace_inv {s t} (hs : Inv s) (h : Run s t) : Inv t := by
  induction h with
  | refl => exact hs
  | step a _ ih => exact ih (step_inv hs a)

def start (ps : List (List TOp × Mem)) (m : Mem) : State :=
  ⟨⟨ps.map (fun (p,r) => ⟨p,r,[]⟩), upd m X 0⟩, fun _ => .idle, m Y⟩

theorem init_inv (ps m) : Inv (start ps m) := by
  left
  simp [start, upd, X, Y, Quiet, buf, List.getElem?_map]
  intro i
  cases ps[i]? <;> rfl

private theorem owner {s : State} (hs : Inv s) {i} (hi : ¬ Quiet (s.pc i) (buf s.hw i)) :
    s.hw.mem X = 1 ∧ Busy (s.pc i) (buf s.hw i) s.hw.mem s.value ∧
    ∀ j, i ≠ j → Quiet (s.pc j) (buf s.hw j) := by
  rcases hs with ⟨-, -, all⟩ | ⟨lock, k, hb, rest⟩
  · exact False.elim (hi (all i))
  · by_cases he : k = i
    · subst k; exact ⟨lock, hb, rest⟩
    · exact False.elim (hi (rest i he))

theorem mutual_exclusion {s : State} (hs : Inv s) {i j} (a : s.pc i = .held)
    (b : s.pc j = .held) : i = j := by
  apply Classical.byContradiction
  intro ne
  exact ((owner hs (fun h => h.1 a)).2.2 j ne).1 b

/-- Every guarded load (including after Window reacquisition) observes the
latest issued protected write, or the initial value if there was none. -/
theorem publication {s : State} (hs : Inv s) {i} (a : s.pc i = .held) :
    readB (buf s.hw i) s.hw.mem Y = s.value :=
  (owner hs (fun h => h.1 a)).2.1.1

def Pending (s : State) (i : Nat) := s.pc i ≠ .held ∧ ∃ l, buf s.hw i = l ++ [(X,0)]

theorem word_iff {s : State} (hs : Inv s) :
    s.hw.mem X = 1 ↔ ∃ i, s.pc i = .held ∨ Pending s i := by
  constructor
  · intro hl
    rcases hs with ⟨hz, -⟩ | ⟨-, i, ⟨-, hb⟩, -⟩
    · omega
    · rcases hb with ⟨h, -⟩ | ⟨h, l, -, he⟩
      · exact ⟨i, .inl h⟩
      · exact ⟨i, .inr ⟨h, l, he⟩⟩
  · rintro ⟨i, h⟩
    apply (owner hs (i := i) ?_).1
    rintro ⟨hn, he⟩
    rcases h with h | ⟨-, l, hl⟩
    · exact hn h
    · simp [he] at hl

theorem pending_excludes {s : State} (hs : Inv s) {i} (hp : Pending s i) :
    ∀ j, s.pc j ≠ .held := by
  obtain ⟨hn, l, he⟩ := hp
  intro j
  by_cases h : i = j
  · exact h ▸ hn
  · exact ((owner hs (i := i) (by simp [Quiet, he])).2.2 j h).1

/-- Dropping or opening a window relinquishes permission at issue. -/
theorem release_pending {s : State} (hs : Inv s) {i} (hi : i < s.hw.ths.length)
    {q : Pc} (hq : q ≠ .held) (held : s.pc i = .held) {a r p}
    (code : s.hw.ths[i].prog = .basic (.st a r) :: p)
    (addr : s.hw.ths[i].regs a = X) (val : s.hw.ths[i].regs r = 0) :
    ∃ d, Move s d ∧ Pending d i ∧ ∀ j, d.pc j ≠ .held := by
  have act : Act s.hw.ths[i] s.hw.mem (s.pc i) s.value
      ⟨p, s.hw.ths[i].regs, s.hw.ths[i].buf ++ [(X,0)]⟩ s.hw.mem q s.value := by
    rw [held]
    generalize s.hw.ths[i] = t at code addr val ⊢
    cases t; simp only at code; subst_vars; exact .release hq addr val
  have move := Move.cpu hi act
  refine ⟨_, move, ?_⟩
  refine (fun hp => ⟨hp, pending_excludes (step_inv hs move) hp⟩) ?_
  refine ⟨by simpa [advance] using hq, s.hw.ths[i].buf, ?_⟩
  simp [advance, buf, hi]

/-- The release reaches the FIFO head only after all data are published.
Its actual flush leaves a free lock, enabling `free_acquire`. -/
theorem release_frees {s : State} (hs : Inv s) {i} (hi : i < s.hw.ths.length)
    (head : ∃ b, buf s.hw i = (X,0)::b) :
    ∃ d, Move s d ∧ d.hw.mem X = 0 ∧ d.hw.mem Y = s.value ∧
      ∀ j, Quiet (d.pc j) (buf d.hw j) := by
  obtain ⟨b, hb⟩ := head
  have eq : s.hw.ths[i].buf = (X,0)::b := by simpa [buf, hi] using hb
  have act : Act s.hw.ths[i] s.hw.mem (s.pc i) s.value
      ⟨s.hw.ths[i].prog, s.hw.ths[i].regs, b⟩ (upd s.hw.mem X 0) (s.pc i) s.value := by
    generalize s.hw.ths[i] = t at eq ⊢
    cases t; simp only at eq; subst_vars; exact .flush
  have move := Move.cpu hi act
  refine ⟨_, move, ?_⟩
  rcases step_inv hs move with good | ⟨bad, -⟩
  · exact good
  · simp [advance, upd] at bad

theorem spinlock_plan {ps m s} (h : Run (start ps m) s) :
    Reach (start ps m).hw s.hw ∧ Inv s ∧
    (∀ i j, s.pc i = .held → s.pc j = .held → i = j) ∧
    (∀ i, s.pc i = .held → readB (buf s.hw i) s.hw.mem Y = s.value) := by
  have hs := trace_inv (init_inv ps m) h
  exact ⟨h.reach, hs, fun _ _ => mutual_exclusion hs, fun _ => publication hs⟩

/-! Concrete controls. r0 has X in 1, Y in 2, one in 3 and zero in 7. -/
private def takeLock : TOp := .cmpxchg 4 1 7 3
private def dropLock : TOp := .basic (.st 1 7)

/-- CPU 0 opens a window. CPU 1 fails before the release drains, retries,
writes one, and drops. CPU 0 reacquires and observes that update. -/
def windowCase := start [([takeLock, dropLock, takeLock, ldY 5], r0),
  ([takeLock, takeLock, stY, dropLock], r0)] (fun _ => 0)

private theorem witnessStep {s t : State} {P : State → Prop} (a : Move s t)
    (h : ∃ u, Run t u ∧ P u) : ∃ u, Run s u ∧ P u := by
  obtain ⟨u, r, p⟩ := h
  exact ⟨u, .step a r, p⟩

set_option maxRecDepth 4096 in
theorem window_observed : ∃ s, Run windowCase s ∧ s.pc 0 = .held ∧
    reg s.hw 0 5 = 1 ∧ s.hw.mem Y = 1 := by
  refine witnessStep (.cpu (i := 0) (by decide) (.cas (by decide) rfl rfl rfl)) ?_
  refine witnessStep (.cpu (i := 0) (by decide) (.release (q := .window) (by decide) rfl rfl)) ?_
  refine witnessStep (.cpu (i := 1) (by decide) (.cas (by decide) rfl rfl rfl)) ?_
  refine witnessStep (.cpu (i := 0) (by decide) .flush) ?_
  refine witnessStep (.cpu (i := 1) (by decide) (.cas (by decide) rfl rfl rfl)) ?_
  refine witnessStep (.cpu (i := 1) (by decide) (.write rfl)) ?_
  refine witnessStep (.cpu (i := 1) (by decide) (.release (q := .idle) (by decide) rfl rfl)) ?_
  refine witnessStep (.cpu (i := 1) (by decide) .flush) ?_
  refine witnessStep (.cpu (i := 1) (by decide) .flush) ?_
  refine witnessStep (.cpu (i := 0) (by decide) (.cas (by decide) rfl rfl rfl)) ?_
  refine witnessStep (.cpu (i := 0) (by decide) (.read rfl)) ?_
  exact ⟨_, .refl _, rfl, rfl, rfl⟩

/-- Mutant: splitting CAS into load and store permits two winners. -/
theorem split_cas_two_winners :
    ∃ d, Reach (init [[ldX 4, stX], [ldX 4, stX]]) d ∧ Final d ∧ bothZero d :=
  exists_final_of_check _ _ (by decide +kernel)

/-- Mutant: move the protected write past unlock. Both CASs succeed but
CPU 1 reads stale data. CPU 0's success plus CPU 1's success forces that order
since CPU 1 never releases. -/
theorem early_unlock_stale :
    ∃ d, Reach (init [[takeLock, dropLock, stY], [takeLock, ldY 5]]) d ∧ Final d ∧
      (bothZero d ∧ reg d 1 5 = 0 ∧ d.mem Y = 1) :=
  exists_final_of_check _ _ (by decide +kernel)

end FormLang.Sys.Tso.Spin
