import FormLang.Sys.Exec

/-! Action-boundary refinement of abstract architectures by compiled statements. -/
namespace FormLang.Architecture
open Isa

/-- Specify the observable state, allowed transitions and costs independently of code. -/
structure Spec (S A : Type) where
  init : S → Prop
  enabled : S → A → Prop
  next : S → A → S → Cost Res → Prop
  safe : S → Prop
  initial : ∀ s, init s → safe s
  preserve : ∀ s a t c, safe s → enabled s a → next s a t c → safe t

variable {S A : Type} {D : Spec S A} {view : MSt → S} {prog : A → Stmt}

/-- The proof obligation is indexed by the statement witness used by the image check.
Existence of an evaluation rules out vacuous refinement by a stuck program. -/
def Implements (D : Spec S A) (view : MSt → S) (prog : A → Stmt) : Prop :=
  ∀ s a, D.safe (view s) → D.enabled (view s) a →
    ∃ t c, Eval (prog a) s t c ∧ D.next (view s) a (view t) c

def Run (prog : A → Stmt) (s : MSt) (a : A) (t : MSt) (c : Cost Res) : Prop :=
  let code := compile (prog a)
  Steps code 0 s code.length t c

theorem Implements.total (h : Implements D view prog) (s : MSt) (a : A)
    (hs : D.safe (view s)) (ha : D.enabled (view s) a) : ∃ t c, Run prog s a t c := by
  obtain ⟨t, c, he, _⟩ := h s a hs ha
  exact ⟨t, c, compile_run he⟩

theorem Implements.refines (h : Implements D view prog) {s t : MSt} {a : A} {c : Cost Res}
    (hs : D.safe (view s)) (ha : D.enabled (view s) a) (run : Run prog s a t c) :
    D.next (view s) a (view t) c ∧ D.safe (view t) := by
  obtain ⟨u, k, he, hn⟩ := h s a hs ha
  obtain ⟨rfl, rfl⟩ := Steps.det (fetch_end _) (compile_run he) run
  exact ⟨hn, D.preserve _ _ _ _ hs ha hn⟩

/-- At each boundary the caller must dispatch an enabled action. No fairness assumed. -/
theorem Implements.trace (h : Implements D view prog) (x : Nat → MSt) (a : Nat → A)
    (c : Nat → Cost Res) (start : D.init (view (x 0)))
    (dispatch : ∀ i, D.enabled (view (x i)) (a i))
    (runs : ∀ i, Run prog (x i) (a i) (x (i+1)) (c i)) :
    ∀ i, D.safe (view (x i)) ∧ D.next (view (x i)) (a i) (view (x (i+1))) (c i) := by
  intro i
  have safe : D.safe (view (x i)) := by
    induction i with
    | zero => exact D.initial _ start
    | succ j ih => exact (h.refines ih (dispatch j) (runs j)).2
  exact ⟨safe, (h.refines safe (dispatch i) (runs i)).1⟩

/-- Changing the implementation changes the type of the required evidence. -/
structure Certified {S A : Type} (D : Spec S A) (view : MSt → S) where
  program : A → Stmt
  checked : Implements D view program

end FormLang.Architecture
