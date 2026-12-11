import FormLang.Core

/-!
# Failures are specified outcomes, never crashes

An interface with failures: each operation either continues with a new state or
stops with an error value, and in both cases reports its exact cost. A
specification names which errors are allowed (for example `outOfMemory`). If
every operation only produces allowed errors, then every program does: panics
outside the spec are unreachable, and running out of memory is an outcome.
-/

namespace FormLang
variable {R : Type}

inductive Out (Err St : Type) where
  | ok  : St → Out Err St
  | err : Err → Out Err St

structure FIface (R : Type) where
  Op : Type
  St : Type
  Err : Type
  step : Op → St → Out Err St × Cost R

namespace FIface
variable (I : FIface R)

def seqF (f g : I.St → Out I.Err I.St × Cost R) (s : I.St) : Out I.Err I.St × Cost R :=
  match f s with
  | (.ok s', c) => let r := g s'; (r.1, c + r.2)
  | (.err e, c) => (.err e, c)

def iterF (f : I.St → Out I.Err I.St × Cost R) : Nat → I.St → Out I.Err I.St × Cost R
  | 0, s => (.ok s, 0)
  | n + 1, s => I.seqF f (iterF f n) s

def exec : Prog I.Op I.St → I.St → Out I.Err I.St × Cost R
  | .op o, s => I.step o s
  | .skip, s => (.ok s, 0)
  | .seq p q, s => I.seqF (exec p) (exec q) s
  | .ite c p q, s => if c s then exec p s else exec q s
  | .rep n p, s => iterF I (exec p) n s

/-- Only errors satisfying `allowed` can occur. -/
def OnlyAllowed (allowed : I.Err → Prop) (f : I.St → Out I.Err I.St × Cost R) : Prop :=
  ∀ s e, (f s).1 = .err e → allowed e

variable {I}

theorem seqF_allowed {allowed : I.Err → Prop} {f g : I.St → Out I.Err I.St × Cost R}
    (hf : OnlyAllowed I allowed f) (hg : OnlyAllowed I allowed g) :
    OnlyAllowed I allowed (I.seqF f g) := by
  intro s e h
  unfold seqF at h
  cases hfs : f s with
  | mk o c =>
    cases o with
    | ok s' => rw [hfs] at h; exact hg s' e h
    | err e' => rw [hfs] at h; cases h; exact hf s e (by rw [hfs])

theorem iterF_allowed {allowed : I.Err → Prop} {f : I.St → Out I.Err I.St × Cost R}
    (hf : OnlyAllowed I allowed f) : ∀ n, OnlyAllowed I allowed (iterF I f n)
  | 0 => fun _ _ h => nomatch h
  | n + 1 => seqF_allowed hf (iterF_allowed hf n)

/-- **No unspecified failures.** If every operation fails only in allowed ways,
every program does. -/
theorem exec_allowed {allowed : I.Err → Prop} (h : ∀ o, OnlyAllowed I allowed (I.step o)) :
    ∀ P, OnlyAllowed I allowed (I.exec P) := by
  intro P
  induction P with
  | op o => exact h o
  | skip => intro _ _ h; nomatch h
  | seq p q hp hq => exact seqF_allowed hp hq
  | ite c p q hp hq =>
    intro s e he; simp only [exec] at he
    cases hc : c s <;> rw [hc] at he
    · exact hq s e he
    · exact hp s e he
  | rep n p hp => exact iterF_allowed hp n

/-- A program with no failing operations never fails at all. -/
theorem exec_never_fails (h : ∀ o, OnlyAllowed I (fun _ => False) (I.step o)) (P) (s e) :
    (I.exec P s).1 ≠ .err e := fun he => exec_allowed h P s e he

end FIface

/-! ## Out of memory as a specified outcome -/

namespace OOM

inductive Res where | alloc deriving DecidableEq
inductive Err where | outOfMemory

/-- A bounded allocator: state is bytes in use; capacity `cap`. -/
def Alloc (cap : Nat) : FIface Res where
  Op := Nat
  St := Nat
  Err := Err
  step n used :=
    if used + n ≤ cap then (.ok (used + n), ⟨fun _ => 1⟩) else (.err .outOfMemory, ⟨fun _ => 1⟩)

/-- Every allocation program either succeeds or reports `outOfMemory`. -/
theorem alloc_total (cap : Nat) :
    ∀ P, FIface.OnlyAllowed (Alloc cap) (fun e => e = .outOfMemory) ((Alloc cap).exec P) :=
  FIface.exec_allowed fun n used e h => by cases e; rfl

/-- Budgets hold: a successful run never exceeds capacity. -/
theorem alloc_within_cap (cap : Nat) (n used u : Nat) (_h : used ≤ cap)
    (hs : ((Alloc cap).step n used).1 = .ok u) : u ≤ cap := by
  simp only [Alloc] at hs
  split at hs
  · cases hs; assumption
  · cases hs

end OOM
/-! ## Synchronous faults and exception fixup tables

A machine instruction may **fault** at an address (a page fault on a user
pointer). The kernel's exception handler looks the faulting `pc` up in a
**fixup table**: with an entry, execution resumes at the landing `pc` with the
state at the fault; without one the fault is an unhandled outcome (an oops).
Both are outcomes of `run`, never crashes of the model.

* `run_no_unhandled`: if every instruction that can fault has a table entry,
  `run` never reports `unhandled`.
* `run_unhandled`: a faulting instruction with no entry *does* report it
  (the table is necessary, not decoration).
* `UserCopy`: `copy_from_user` with fault recovery. `uc_run` gives the exact
  outcome: it returns the count of words **not** copied, the copied prefix is
  exactly the user words before the first fault, the rest of the destination
  is untouched, and `uc_fault_at` names the faulting user address.
-/

namespace Fixup

/-- Instructions: a data operation `op` (may fault), a conditional jump, a
jump. `pc` past the end halts. -/
inductive Ins (O St : Type) where
  | op : O → Ins O St
  | bnz : (St → Bool) → Nat → Ins O St
  | jmp : Nat → Ins O St

/-- Outcome when a run does not finish normally. -/
inductive Stop where
  /-- Fault at `addr` by the instruction at `pc` with no fixup entry. -/
  | unhandled (pc addr : Nat)
  /-- Out of fuel (a model artefact, not a machine outcome). -/
  | fuel
deriving DecidableEq

/-- Fixup table: faulting `pc` ↦ landing `pc`. -/
abbrev Table := List (Nat × Nat)

def lookup (t : Table) (pc : Nat) : Option Nat := (t.find? (·.1 = pc)).map (·.2)

variable {O St : Type}

/-- Run with a fixup table. `sem o s` is `.ok s'` or `.error addr` (a fault). -/
def run (sem : O → St → Except Nat St) (P : List (Ins O St)) (t : Table) :
    Nat → Nat → St → Out Stop St
  | 0, _, _ => .err .fuel
  | f + 1, pc, s =>
    match P[pc]? with
    | none => .ok s
    | some (.jmp l) => run sem P t f l s
    | some (.bnz c l) => run sem P t f (if c s then l else pc + 1) s
    | some (.op o) =>
      match sem o s with
      | .ok s' => run sem P t f (pc + 1) s'
      | .error a =>
        match lookup t pc with
        | some l => run sem P t f l s
        | none => .err (.unhandled pc a)

/-- Every instruction that can fault has a fixup entry. -/
def Covers (sem : O → St → Except Nat St) (P : List (Ins O St)) (t : Table) : Prop :=
  ∀ pc o s a, P[pc]? = some (.op o) → sem o s = .error a → lookup t pc ≠ none

/-- **Covered faults are never unhandled.** -/
theorem run_no_unhandled {sem : O → St → Except Nat St} {P : List (Ins O St)} {t : Table}
    (h : Covers sem P t) : ∀ f pc s p a, run sem P t f pc s ≠ .err (.unhandled p a) := by
  intro f
  induction f with
  | zero => intro _ _ _ _ e; simp [run] at e
  | succ f ih =>
    intro pc s p a e
    simp only [run] at e
    split at e
    · cases e
    · exact ih _ _ _ _ e
    · exact ih _ _ _ _ e
    · next o hp =>
      split at e
      · exact ih _ _ _ _ e
      · next a' ha =>
        split at e
        · exact ih _ _ _ _ e
        · next hl => exact h pc o s a' hp ha hl

/-- **The table is necessary.** A fault with no entry is reported, with its
`pc` and address. -/
theorem run_unhandled {sem : O → St → Except Nat St} {P : List (Ins O St)} {t : Table}
    {f pc : Nat} {s : St} {o : O} {a : Nat} (hp : P[pc]? = some (.op o))
    (ha : sem o s = .error a) (hl : lookup t pc = none) :
    run sem P t (f + 1) pc s = .err (.unhandled pc a) := by
  simp [run, hp, ha, hl]

/-! ### `copy_from_user` with fault recovery -/

namespace UserCopy

/-- `user a`: the user word at virtual `a`, or `none` if the access faults. -/
structure USt where
  user : Nat → Option Nat
  dst : Nat → Nat
  i : Nat
  tmp : Nat
  rem : Nat

inductive UOp | ld (src : Nat) | st (dst : Nat) | ret (n : Nat)

def sem : UOp → USt → Except Nat USt
  | .ld src, s => match s.user (src + s.i) with
    | some v => .ok { s with tmp := v }
    | none => .error (src + s.i)
  | .st d, s => .ok { s with dst := fun x => if x = d + s.i then s.tmp else s.dst x, i := s.i + 1 }
  | .ret n, s => .ok { s with rem := n - s.i }

/-- ```
0: if i = n goto 4
1: tmp := user[src + i]      ; may fault, fixup → 4
2: dst[d + i] := tmp; i += 1
3: goto 0
4: rem := n - i              ; return bytes not copied
``` -/
def prog (src d n : Nat) : List (Ins UOp USt) :=
  [.bnz (fun s => s.i == n) 4, .op (.ld src), .op (.st d), .jmp 0, .op (.ret n)]

def table : Table := [(1, 4)]

theorem covers (src d n : Nat) : Covers sem (prog src d n) table := by
  intro pc o s a hp _
  rename_i ha
  rcases pc with _ | _ | _ | _ | _ | pc <;> simp [prog] at hp <;> subst hp
  · simp [lookup, table]
  · simp [sem] at ha
  · simp [sem] at ha

/-- Specification: copy words `i..` until `n` or the first faulting word. -/
def spec (user : Nat → Option Nat) (src d n : Nat) (dst : Nat → Nat) (i : Nat) :
    (Nat → Nat) × Nat :=
  if i < n then
    match user (src + i) with
    | some v => spec user src d n (fun x => if x = d + i then v else dst x) (i + 1)
    | none => (dst, i)
  else (dst, i)
termination_by n - i

theorem spec_some {user : Nat → Option Nat} {src d n : Nat} {dst : Nat → Nat} {i v : Nat}
    (hi : i < n) (hu : user (src + i) = some v) :
    spec user src d n dst i = spec user src d n (fun x => if x = d + i then v else dst x) (i + 1) := by
  rw [spec]; simp [hi, hu]

/-- **Exact outcome.** From `i ≤ n` with enough fuel, the copy returns
normally (never `unhandled`), with `dst` and the stop index as in `spec`, and
`rem` = words not copied. -/
theorem uc_run (src d n : Nat) : ∀ (k : Nat) (s : USt), n - s.i = k → s.i ≤ n →
    ∀ f, 4 * k + 3 ≤ f → ∃ s', run sem (prog src d n) table f 0 s = .ok s' ∧
      s'.user = s.user ∧ s'.dst = (spec s.user src d n s.dst s.i).1 ∧
      s'.rem = n - (spec s.user src d n s.dst s.i).2 := by
  intro k
  induction k with
  | zero =>
    intro s hk hi f hf
    have e : s.i = n := by omega
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 3 := ⟨f - 3, by omega⟩
    refine ⟨{ s with rem := n - s.i }, ?_, rfl, ?_, ?_⟩
    · simp [run, prog, e, sem]
    · rw [spec]; simp [e]
    · rw [spec]; simp [e]
  | succ k ih =>
    intro s hk hi f hf
    have hlt : s.i < n := by omega
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by omega⟩
    cases hu : s.user (src + s.i) with
    | none =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
      refine ⟨{ s with rem := n - s.i }, ?_, rfl, ?_, ?_⟩
      · simp [run, prog, sem, hu, lookup, table, Nat.ne_of_lt hlt]
      · rw [spec]; simp [hlt, hu]
      · rw [spec]; simp [hlt, hu]
    | some v =>
      let nd : Nat → Nat := fun x => if x = d + s.i then v else s.dst x
      let s1 : USt := { s with tmp := v, i := s.i + 1, dst := nd }
      obtain ⟨s', h1, h2, h3, h4⟩ := ih s1 (by simp [s1]; omega) (by simp [s1]; omega) f (by omega)
      refine ⟨s', ?_, h2, ?_, ?_⟩
      · have : run sem (prog src d n) table (f + 4) 0 s = run sem (prog src d n) table f 0 s1 := by
          simp [run, prog, sem, hu, Nat.ne_of_lt hlt, s1, nd]
        rw [this, h1]
      · rw [h3, spec_some hlt hu]
      · rw [h4, spec_some hlt hu]

/-- **What `spec` means.** It stops at `j` with `i ≤ j ≤ n`; every user word
in `[i, j)` was readable and is copied to `d + m`; if `j < n` the word at
`src + j` faults; destination words outside `d + [i, j)` are untouched. -/
theorem spec_props (user : Nat → Option Nat) (src d n : Nat) : ∀ k (dst : Nat → Nat) i,
    n - i = k → i ≤ n →
    let r := spec user src d n dst i
    i ≤ r.2 ∧ r.2 ≤ n ∧
      (∀ m, i ≤ m → m < r.2 → user (src + m) = some (r.1 (d + m))) ∧
      (r.2 < n → user (src + r.2) = none) ∧
      (∀ x, (∀ m, i ≤ m → m < r.2 → x ≠ d + m) → r.1 x = dst x) := by
  intro k
  induction k with
  | zero =>
    intro dst i hk hi
    have e : ¬ i < n := by omega
    rw [spec]; simp only [e, ↓reduceIte]
    refine ⟨Nat.le_refl _, hi, fun m h1 h2 => absurd h2 (by omega), ?_, ?_⟩ <;> simp
  | succ k ih =>
    intro dst i hk hi
    have hlt : i < n := by omega
    cases hu : user (src + i) with
    | none =>
      rw [spec]; simp only [hlt, ↓reduceIte, hu]
      refine ⟨Nat.le_refl _, hi, fun m h1 h2 => absurd h2 (by omega), ?_, ?_⟩ <;> simp
    | some v =>
      rw [spec_some hlt hu]
      obtain ⟨a1, a2, a3, a4, a5⟩ := ih (fun x => if x = d + i then v else dst x) (i + 1)
        (by omega) (by omega)
      refine ⟨by omega, a2, ?_, a4, ?_⟩
      · intro m h1 h2
        rcases Nat.eq_or_lt_of_le h1 with e | h1
        · subst e; rw [a5 (d + i) (fun m' h1' _ e => by omega)]; simp [hu]
        · exact a3 m h1 h2
      · intro x hx
        rw [a5 x (fun m h1 h2 => hx m (by omega) h2)]
        simp [hx i (Nat.le_refl _) (by omega)]

/-- **`copy_from_user` contract.** Started at `i = 0`, the run returns
normally with `rem = n - j` where the first `j` words were copied exactly, the
word at `src + j` faulted if `rem ≠ 0`, and nothing else in `dst` changed. -/
theorem uc_contract (src d n : Nat) (s : USt) (h0 : s.i = 0) :
    ∃ s' j, run sem (prog src d n) table (4 * n + 3) 0 s = .ok s' ∧ s'.rem = n - j ∧ j ≤ n ∧
      (∀ m < j, s.user (src + m) = some (s'.dst (d + m))) ∧
      (j < n → s.user (src + j) = none) ∧
      (∀ x, (∀ m < j, x ≠ d + m) → s'.dst x = s.dst x) := by
  obtain ⟨s', h1, _, h3, h4⟩ := uc_run src d n (n - s.i) s rfl (by omega) (4 * n + 3) (by omega)
  obtain ⟨_, a2, a3, a4, a5⟩ := spec_props s.user src d n (n - s.i) s.dst s.i rfl (by omega)
  refine ⟨s', _, h1, h4, a2, fun m hm => h3 ▸ a3 m (by omega) hm, a4,
    fun x hx => h3 ▸ a5 x (fun m _ h2 => hx m h2)⟩

/-- Fully mapped source: everything is copied and `rem = 0`. -/
theorem uc_total (src d n : Nat) (s : USt) (h0 : s.i = 0)
    (hm : ∀ m < n, s.user (src + m) ≠ none) :
    ∃ s', run sem (prog src d n) table (4 * n + 3) 0 s = .ok s' ∧ s'.rem = 0 ∧
      ∀ m < n, s.user (src + m) = some (s'.dst (d + m)) := by
  obtain ⟨s', j, h1, h2, h3, h4, h5, _⟩ := uc_contract src d n s h0
  have hj : j = n := by
    rcases Nat.lt_or_ge j n with h | h
    · exact absurd (h5 h) (hm j h)
    · omega
  subst hj
  exact ⟨s', h1, by omega, h4⟩

/-- Regression: an unmapped user page with the fixup entry returns `rem = 2`;
with an empty table the same program is an unhandled fault at `pc 1`,
address `src = 100`. -/
def s0 : USt := ⟨fun _ => none, fun _ => 0, 0, 0, 0⟩

example : (match run sem (prog 100 0 2) table 20 0 s0 with
    | .ok s => s.rem | .err _ => 99) = 2 := rfl
example : (match run sem (prog 100 0 2) [] 20 0 s0 with
    | .ok _ => false | .err e => e == .unhandled 1 100) = true := rfl

end UserCopy
end Fixup

end FormLang
