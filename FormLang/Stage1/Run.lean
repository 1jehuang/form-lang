import FormLang.SelfHost
import FormLang.Sys.Exec

/-!
# Stage 1 infrastructure: functional-correctness reasoning about `Stmt`

`Runs s st Q`: from `st`, `s` terminates (some `Eval` derivation, any cost) in a
state satisfying `Q`. This is all `CompilerSpec` needs. Loop-free code is
evaluated by the function `lrun`, so its verification conditions are discharged
by `simp`. `At` (the I/O contract: a word list sits at an address) gets its
algebra here too.
-/

set_option linter.deprecated false

namespace FormLang.SelfHost.Stage1
open Isa

def Runs (s : Stmt) (st : MSt) (Q : MSt → Prop) : Prop := ∃ st' c, Eval s st st' c ∧ Q st'

theorem Runs.mono {s : Stmt} {st : MSt} {Q Q' : MSt → Prop} (h : Runs s st Q)
    (hq : ∀ st, Q st → Q' st) : Runs s st Q' :=
  let ⟨st', c, e, q⟩ := h; ⟨st', c, e, hq _ q⟩

theorem Runs.seq {s t : Stmt} {st : MSt} {Q : MSt → Prop}
    (h : Runs s st fun st1 => Runs t st1 Q) : Runs (.seq s t) st Q :=
  let ⟨_, _, e1, ⟨st2, _, e2, q⟩⟩ := h; ⟨st2, _, .seq e1 e2, q⟩

/-- Loop-free code (basic, sequencing, branches, empty asm). -/
def LoopFree : Stmt → Bool
  | .basic _ => true
  | .seq s t => LoopFree s && LoopFree t
  | .ifz _ s t => LoopFree s && LoopFree t
  | .asm [] => true
  | _ => false

/-- Final state of loop-free code. -/
def lrun : Stmt → MSt → MSt
  | .basic b, st => execB b st
  | .seq s t, st => lrun t (lrun s st)
  | .ifz r s t, st => if st.regs r = 0 then lrun s st else lrun t st
  | _, st => st

theorem lrun_runs : ∀ (s : Stmt), LoopFree s = true → ∀ st, ∃ c, Eval s st (lrun s st) c
  | .basic b, _, st => ⟨_, .basic⟩
  | .seq s t, h, st => by
    simp only [LoopFree, Bool.and_eq_true] at h
    obtain ⟨c1, e1⟩ := lrun_runs s h.1 st
    obtain ⟨c2, e2⟩ := lrun_runs t h.2 (lrun s st)
    exact ⟨_, .seq e1 e2⟩
  | .ifz r s t, h, st => by
    simp only [LoopFree, Bool.and_eq_true] at h
    by_cases hr : st.regs r = 0
    · obtain ⟨c, e⟩ := lrun_runs s h.1 st
      exact ⟨_, by simp only [lrun, hr, if_true]; exact .ifz_z hr e⟩
    · obtain ⟨c, e⟩ := lrun_runs t h.2 st
      exact ⟨_, by simp only [lrun, hr, if_false]; exact .ifz_nz hr e⟩
  | .asm [], _, st => ⟨_, .asm .refl⟩
  | .asm (_ :: _), h, _ => by simp [LoopFree] at h
  | .whilenz .., h, _ => by simp [LoopFree] at h

theorem Runs.lf {s : Stmt} (hs : LoopFree s = true) {st : MSt} {Q : MSt → Prop}
    (h : Q (lrun s st)) : Runs s st Q :=
  let ⟨c, e⟩ := lrun_runs s hs st; ⟨_, c, e, h⟩

theorem Runs.ifz {r : Nat} {s t : Stmt} {st : MSt} {Q : MSt → Prop}
    (hz : st.regs r = 0 → Runs s st Q) (hn : st.regs r ≠ 0 → Runs t st Q) :
    Runs (.ifz r s t) st Q := by
  by_cases h : st.regs r = 0
  · obtain ⟨st', c, e, q⟩ := hz h; exact ⟨st', _, .ifz_z h e, q⟩
  · obtain ⟨st', c, e, q⟩ := hn h; exact ⟨st', _, .ifz_nz h e, q⟩

/-- Loop rule: `I n st` with `n` a decreasing measure. -/
theorem Runs.loop {r : Nat} {body : Stmt} (I : Nat → MSt → Prop) (Q : MSt → Prop)
    (hexit : ∀ n st, I n st → st.regs r = 0 → Q st)
    (hstep : ∀ n st, I n st → st.regs r ≠ 0 → Runs body st fun st' => ∃ m < n, I m st') :
    ∀ n st, I n st → Runs (.whilenz r body) st Q := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro st hi
    by_cases hr : st.regs r = 0
    · exact ⟨st, _, .w_z hr, hexit n st hi hr⟩
    · obtain ⟨st1, c1, e1, m, hm, hi1⟩ := hstep n st hi hr
      obtain ⟨st2, c2, e2, q⟩ := ih m hm st1 hi1
      exact ⟨st2, _, .w_nz hr e1 e2, q⟩

/-! ## `upd` evaluation -/

@[simp] theorem upd_apply (f : Nat → Nat) (k v j : Nat) :
    upd f k v j = if j = k then v else f j := rfl

/-! ## The I/O contract: `At` algebra -/

@[simp] theorem At_nil (m : Nat → Nat) (a : Nat) : At m a [] := fun _ h => by simp at h

theorem At_cons {m : Nat → Nat} {a x : Nat} {xs : List Nat} :
    At m a (x :: xs) ↔ m a = x ∧ At m (a + 1) xs := by
  constructor
  · intro h
    refine ⟨by have := h 0 (by simp); simpa using this, fun i hi => ?_⟩
    have := h (i + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simp at hi; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem At_append {m : Nat → Nat} {a : Nat} {xs ys : List Nat} :
    At m a (xs ++ ys) ↔ At m a xs ∧ At m (a + xs.length) ys := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, At_cons, ih, List.length_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by simpa [Nat.add_assoc, Nat.add_comm 1] using h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by simpa [Nat.add_assoc, Nat.add_comm 1] using h3⟩

theorem At_get {m : Nat → Nat} {a : Nat} {xs : List Nat} (h : At m a xs) (i : Nat)
    (hi : i < xs.length) : m (a + i) = xs[i] := h i hi

/-- Writes outside a region leave it intact. -/
theorem At_frame {m m' : Nat → Nat} {a : Nat} {xs : List Nat} (h : At m a xs)
    (hm : ∀ k, a ≤ k → k < a + xs.length → m' k = m k) : At m' a xs := fun i hi => by
  rw [hm _ (by omega) (by omega)]; exact h i hi

theorem At_upd_out {m : Nat → Nat} {a k v : Nat} {xs : List Nat} (h : At m a xs)
    (hk : k < a ∨ a + xs.length ≤ k) : At (upd m k v) a xs :=
  At_frame h fun j h1 h2 => by simp only [upd_apply]; rw [if_neg (by omega)]

/-- Appending one word at the end of a region. -/
theorem At_snoc {m : Nat → Nat} {a : Nat} {xs : List Nat} (h : At m a xs) (v : Nat) :
    At (upd m (a + xs.length) v) a (xs ++ [v]) := by
  rw [At_append]
  refine ⟨At_upd_out h (by omega), ?_⟩
  rw [At_cons]; simp

end FormLang.SelfHost.Stage1
