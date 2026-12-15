import FormLang.Backend.Rv64Proof

/-! A checked, terminating execution of the word-addressed Sys subset used
by `affine.form`. Use `Isa.Stmt`, `Isa.MSt` and the standard operations, but
**not** the no-overflow hypothesis for addition. The observation window is
in words. It contains the scratch banks, verdict and largest framed input.
- unlimited arithmetic is used only to form the arguments to the reduction
- subtraction is `Isa.execB`'s truncated subtraction
- out-of-window memory operations, subword operations and inline asm have
  no derivation here.
-/
namespace FormLang.Stage2.AffineGuest
open Isa

abbrev window : Nat := 2097152

def plus (a b : Nat) : Nat := (a + b) % 2^64

def act (b : Basic) (s : MSt) : MSt :=
  match b with
  | .add d a c => { s with regs := upd s.regs d (plus (s.regs a) (s.regs c)) }
  | _ => execB b s

def ready : Basic → MSt → Prop
  | .ld _ a, s | .st a _, s => s.regs a < window
  | .ldw .., _ | .stw .., _ => False
  | .li _ n, _ => n < 2^64
  | _, _ => True

/-- Big-step semantics. Nonzero loop tests and both branches look at the
actual registers, not at a predicate on an abstract checker input. -/
inductive Exec : Stmt → MSt → MSt → Prop where
  | basic {b s} : ready b s → Exec (.basic b) s (act b s)
  | seq {p q s t u} : Exec p s t → Exec q t u → Exec (.seq p q) s u
  | zero {r p q s t} : s.regs r = 0 → Exec p s t → Exec (.ifz r p q) s t
  | nonzero {r p q s t} : s.regs r ≠ 0 → Exec q s t → Exec (.ifz r p q) s t
  | stop {r p s} : s.regs r = 0 → Exec (.whilenz r p) s s
  | more {r p s t u} : s.regs r ≠ 0 → Exec p s t → Exec (.whilenz r p) t u →
      Exec (.whilenz r p) s u

theorem Exec.det {p s t u} (h : Exec p s t) (k : Exec p s u) : u = t := by
  induction h generalizing u with
  | basic => cases k; rfl
  | seq _ _ ih jh => cases k with | seq a b => cases ih a; exact jh b
  | zero _ _ ih | nonzero _ _ ih => cases k <;> first | contradiction | apply ih; assumption
  | stop => cases k <;> first | contradiction | rfl
  | more _ _ _ ih jh => cases k with
    | stop => contradiction
    | more _ a b => cases ih a; exact jh b

/-- Verification conditions for loop-free blocks. These generate all memory
bounds, as well as the supplied postcondition. Loops use `Exec.more` by induction. -/
def wp : Stmt → MSt → (MSt → Prop) → Prop
  | .basic b, s, Q => ready b s ∧ Q (act b s)
  | .seq p q, s, Q => wp p s (fun t => wp q t Q)
  | .ifz r p q, s, Q => if s.regs r = 0 then wp p s Q else wp q s Q
  | _, _, _ => False

theorem wp_exec {p s Q} (h : wp p s Q) : ∃ t, Exec p s t ∧ Q t := by
  induction p generalizing s Q with
  | basic => rw [wp] at h; exact ⟨_, .basic h.1, h.2⟩
  | seq _ _ ih jh =>
    rw [wp] at h
    obtain ⟨_, a, b⟩ := ih h
    obtain ⟨_, c, d⟩ := jh b
    exact ⟨_, .seq a c, d⟩
  | ifz _ _ _ ih jh =>
    rw [wp] at h
    split at h
    · obtain ⟨_, a, b⟩ := ih h; exact ⟨_, .zero (by assumption) a, b⟩
    · obtain ⟨_, a, b⟩ := jh h; exact ⟨_, .nonzero (by assumption) a, b⟩
  | whilenz | asm => cases h

/-! A direct simulation into the existing backend. We reuse `Rv64.sim` for
all instructions except add. For add we use the same lowering layout and
register relation but establish the result for *all* sums via `Rv64.wr`. -/
open Backend.Rv64

private def Path (C : List Instr) (a : Int) (s : MSt) (b : Int) (t : MSt) : Prop :=
  ∀ ⦃P gp x⦄, lowerA C = .ok P → Rel gp window s x →
    ∃ y n, RSteps P (start C a.toNat) x (start C b.toNat) y n ∧ Rel gp window t y

private theorem Path.trans {C a s b t c u} (h : Path C a s b t) (k : Path C b t c u) :
    Path C a s c u := by
  intro P gp x ok rel
  obtain ⟨_, _, r, r'⟩ := h ok rel
  obtain ⟨_, _, q, q'⟩ := k ok r'
  exact ⟨_, _, r.trans q, q'⟩

private theorem Path.cast {C a s b t a' b'} (h : Path C a s b t)
    (ha : a = a') (hb : b = b') : Path C a' s b' t := by subst a' b'; exact h

private theorem ordinary {C pc i s} (loc : CodeAt C pc [i]) (safe : Safe window i s) :
    Path C pc s (stepI i pc s).1 (stepI i pc s).2.1 := by
  intro P gp x ok rel
  obtain ⟨h0, h1, _⟩ := fetch_some loc.one
  have one := SRun.step loc.one rfl safe .refl
  obtain ⟨_, r, rel', _⟩ := sim ok one x h0 (by omega) rel
  exact ⟨_, _, r, rel'⟩

private theorem wrap (a b : Nat) : wr ((a : Int) + b) = plus a b := by
  unfold wr plus
  omega

private theorem wrapping {C pc d a b} (loc : CodeAt C pc [.basic (.add d a b)]) (s : MSt) :
    Path C pc s (pc + 1) (act (.add d a b) s) := by
  intro P gp x ok rel
  obtain ⟨h0, hk, get⟩ := fetch_some loc.one
  rw [List.getElem?_eq_getElem hk, Option.some.injEq] at get
  obtain ⟨chunk, pre, post, hb, shape, hp⟩ := (lowerFrom_layout C C 0 P ok).1 pc.toNat hk
  rw [Nat.zero_add, get] at hb
  obtain ⟨hd, ha, hb', rfl⟩ := lowerB_add hb
  have hf : fetchR P pre.length = some (.add (5+d) (5+a) (5+b)) := by rw [shape]; simp [fetchR]
  have here : pre.length = start C pc.toNat := hp
  have there : (start C (pc + 1).toNat : Int) = (pre.length : Int) + 1 := by
    rw [show (pc+1).toNat = pc.toNat + 1 by omega, start_succ C hk, get,
      rvLen_add hd ha hb', here, Int.natCast_add]
    rfl
  rw [there, ← here]
  refine ⟨_, _, RSteps.one hf rfl, ?_⟩
  rw [exec1, rel.rd ha, rel.rd hb', wrap]
  exact rel.set hd (Nat.mod_lt _ (by decide : 0 < 2^64))

private theorem basic_path {C pc b s} (loc : CodeAt C pc [.basic b]) (h : ready b s) :
    Path C pc s (pc + 1) (act b s) := by
  cases b with
  | add => exact wrapping loc s
  | ld | st => exact ordinary loc h
  | ldw | stw => cases h
  | li | sub | fence => exact ordinary (s := s) loc trivial

private theorem compiled {p s t} (h : Exec p s t) :
    ∀ {C pc}, CodeAt C pc (compile p) → Path C pc s (pc + (compile p).length) t := by
  induction h with
  | basic h => intro C pc loc; exact basic_path loc h
  | seq _ _ ih jh =>
    intro C pc loc
    simp only [compile] at loc ⊢
    exact ((ih loc.left).trans (jh loc.right)).cast rfl (by simp; omega)
  | @zero r p q s t hz _ ih =>
    intro C pc loc
    simp only [compile] at loc ⊢
    have branch := ordinary (s := s) loc.left.left.left trivial
    simp only [stepI, hz, ite_true] at branch
    exact (branch.trans ((ih loc.right).cast (by simp; omega) rfl)).cast rfl (by simp; omega)
  | @nonzero r p q s t hn _ ih =>
    intro C pc loc
    simp only [compile] at loc ⊢
    have branch := ordinary (s := s) loc.left.left.left trivial
    have jump := ordinary (s := t) loc.left.right trivial
    simp only [stepI, hn, ite_false] at branch
    simp only [stepI] at jump
    have body := ih loc.left.left.right
    exact ((branch.trans (body.cast (by simp) rfl)).trans
      (jump.cast (by simp; omega) rfl)).cast rfl (by simp; omega)
  | @stop r p s hz =>
    intro C pc loc
    simp only [compile] at loc ⊢
    have branch := ordinary (s := s) loc.left.left trivial
    simp only [stepI, hz, ite_true] at branch
    exact branch.cast rfl (by simp; omega)
  | @more r p s t u hn _ _ ih jh =>
    intro C pc loc
    have loop := jh loc
    simp only [compile] at loc
    have branch := ordinary (s := s) loc.left.left trivial
    have jump := ordinary (s := t) loc.right trivial
    simp only [stepI, hn, ite_false] at branch
    simp only [stepI] at jump
    have body := ih loc.left.right
    refine ((branch.trans (body.cast (by simp) rfl)).trans (jump.cast ?_ ?_)).trans loop
    · simp; omega
    · simp; omega

/-- The existing compiler and RV64 lowering carry this execution, including
arbitrarily many overflowing additions, to the final ECALL. -/
theorem Exec.rv64 {p s t P gp x} (h : Exec p s t) (ok : lowerA (compile p) = .ok P)
    (rel : Rel gp window s x) :
    ∃ y n, RSteps P 0 x (start (compile p) (compile p).length) y n ∧
      Rel gp window t y ∧ fetchR P (start (compile p) (compile p).length) = some .ecall := by
  obtain ⟨y, n, run, rel'⟩ := compiled h (codeAt_self _) ok rel
  exact ⟨y, n, by simpa [start] using run, rel', sim_halt ok⟩

end FormLang.Stage2.AffineGuest
