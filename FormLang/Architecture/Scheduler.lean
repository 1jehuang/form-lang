import FormLang.Architecture.Synthesis
import FormLang.Sys.Kernel

/-! Specialize kernel yield for a two-tenant ring without caching any registers. -/
namespace FormLang.Architecture.Synthesis.Scheduler
open Isa Sys Sys.Kernel

def ready (s : MSt) : Prop := Ring 2 s.mem ∧ ∃ i, i < 2 ∧ s.mem CUR = rec i

def step (s t : MSt) : Prop :=
  t.mem CUR = s.mem (s.mem CUR + 3) ∧ t.regs 20 = s.mem (s.mem CUR + 3) ∧
  ∀ j, j ≠ CUR → t.mem j = s.mem j

theorem preserves {s t : MSt} (hs : ready s) (h : step s t) : ready t := by
  obtain ⟨ring, i, hi, hc⟩ := hs
  refine ⟨fun j hj => ?_, (i + 1) % 2, Nat.mod_lt _ (by decide), ?_⟩
  · rw [h.2.2 _ (by simp [rec, TT, CUR]; omega)]
    exact ring j hj
  · rw [h.1, hc, ring i hi]

def spec : Spec MSt Unit where
  init := ready
  safe := ready
  enabled _ _ := True
  next s _ t _ := step s t
  initial _ h := h
  preserve _ _ _ _ hs _ h := preserves hs h

inductive Plan where
  | baseline | arithmetic
  deriving DecidableEq, Repr
open Plan

/-- The two addresses are 64 and 68. Their sum minus either gives the other. -/
theorem other (s : MSt) (hs : ready s) : 132 - s.mem CUR = s.mem (s.mem CUR + 3) := by
  obtain ⟨ring, i, hi, hc⟩ := hs
  rw [hc, ring i hi]
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> rfl

def fast : Stmt :=
  .seq (.basic (.li 16 CUR)) (.seq (.basic (.ld 17 16))
    (.seq (.basic (.li 18 132)) (.seq (.basic (.sub 20 18 17)) (.basic (.st 16 20)))))

def program : Plan → Unit → Sys Unit
  | baseline, _ => do let _ ← Kernel.yield; pure ()
  | arithmetic, _ => emit fast

theorem straight (p : Plan) : Straight (gen (program p ())) = true := by cases p <;> rfl

theorem correct (p : Plan) (s : MSt) (hs : ready s) :
    step s (srun (gen (program p ())) s) := by
  cases p with
  | baseline =>
    obtain ⟨hc, hr, hf, _⟩ := yield_spec s
    exact ⟨hc, hr, hf⟩
  | arithmetic =>
    change step s (srun fast s)
    refine ⟨other s hs, other s hs, fun j hj => ?_⟩
    simp [fast, srun, execB, upd, hj]

def build (p : Plan) : Certified spec id where
  program := program p
  checked s _ hs _ := ⟨_, _, straight_eval _ (straight p) s, correct p s hs⟩

def family : Family Plan spec id := Family.straight build fun p _ => straight p

/-- Transfer kernel fairness to compiled runs. The two possible witnesses are
    the current tenant and the tenant immediately after this dispatch. -/
theorem fair (p : Plan) (x : Nat → MSt) (c : Nat → Cost Res) (hs : ready (x 0))
    (runs : ∀ n, Run (family.build p).program (x n) () (x (n+1)) (c n))
    (n j : Nat) (hj : j < 2) : ∃ k, k < 2 ∧ (x (n+k)).mem CUR = rec j := by
  obtain ⟨safe, next⟩ := (family.build p).checked.trace x (fun _ => ()) c hs (fun _ => trivial) runs n
  obtain ⟨ring, i, hi, hc⟩ := (show ready (x n) from safe)
  obtain ⟨k, hk, he⟩ := yield_fair 2 i j (x n) ring hi hj hc
  refine ⟨k, hk, ?_⟩
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · exact he
  · exact (show step (x n) (x (n+1)) from next).1.trans ((yield_spec (x n)).1.symm.trans he)

def pool : List Plan := [baseline, arithmetic]

theorem baseline_price : family.price baseline () = mk 6 2 1 0 := Kernel.yield_cost

theorem arithmetic_price : family.price arithmetic () = mk 5 1 1 0 := by
  apply cost_ext <;> rfl

theorem frontier : family.frontier () (fun _ => true) pool = [arithmetic] := by decide

theorem optimal (p : Plan) : family.price arithmetic () ≤ family.price p () := by
  intro r
  cases p <;> cases r <;> decide

end FormLang.Architecture.Synthesis.Scheduler
