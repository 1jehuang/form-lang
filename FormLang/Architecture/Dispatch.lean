import FormLang.Architecture.Search
import FormLang.Architecture.Scheduler

/-! Discover a new scheduler controller from two partial optimizations. -/
namespace FormLang.Architecture.Synthesis.Dispatch
open Isa Sys Sys.Kernel Scheduler Scheduler.Plan

inductive Action where
  | tick | peek
  deriving DecidableEq, Repr
open Action

/-- A peek reports the next tenant but does not dispatch it. -/
def controller : Spec MSt Action where
  init := ready
  safe := ready
  enabled _ _ := True
  next s a t _ := match a with
    | tick => Scheduler.step s t
    | peek => t.mem = s.mem ∧ t.regs 20 = s.mem (s.mem CUR + 3)
  initial _ h := h
  preserve s a t _ hs _ hn := by
    cases a with
    | tick => exact preserves hs hn
    | peek => unfold ready; rw [hn.1]; exact hs

def inspect : Plan → Stmt
  | baseline => .seq (.basic (.li 16 CUR)) (.seq (.basic (.ld 17 16))
      (.seq (.basic (.li 18 3)) (.seq (.basic (.add 19 17 18)) (.basic (.ld 20 19)))))
  | arithmetic => .seq (.basic (.li 16 CUR)) (.seq (.basic (.ld 17 16))
      (.seq (.basic (.li 18 132)) (.basic (.sub 20 18 17))))

def action (p : Plan) : Action → Sys Unit
  | tick => Scheduler.program p ()
  | peek => emit (inspect p)

theorem linear (p : Plan) (a : Action) : Straight (gen (action p a)) = true := by
  cases a <;> cases p <;> rfl

def certified (p : Plan) : Certified controller id where
  program := action p
  checked s a hs _ := by
    refine ⟨_, _, straight_eval _ (linear p a) s, ?_⟩
    cases a with
    | tick => exact Scheduler.correct p s hs
    | peek =>
      cases p with
      | baseline => exact ⟨rfl, rfl⟩
      | arithmetic => exact ⟨rfl, other s hs⟩

def designs := Family.straight certified linear
abbrev Policy := Action → Plan

def optimizeTick : Policy | tick => arithmetic | peek => baseline
def optimizePeek : Policy | tick => baseline | peek => arithmetic
def training := [optimizeTick, optimizePeek]
def fallback : Policy := fun _ => baseline
def work := [tick, peek, tick]
def unrestricted (_ : Policy) := true

def results := Grammar.solve designs training fallback work unrestricted [optimizeTick]

/-- The inferred controller is neither supplied example. One branch is skipped
before generation. Disallowing the seed forces that branch back into play. -/
def groups := Grammar.branches designs (Grammar.learn training) fallback tick work
example : groups.map (Branch.skip unrestricted [optimizeTick]) = [false, true] := by decide
example : groups.map (Branch.skip (fun _ => false) [optimizeTick]) = [false, false] := by decide
example : (Grammar.discover training fallback work).length = 4 := by decide
example : (Grammar.solve designs training fallback work (fun p => p tick == baseline)
    [optimizeTick]).map (fun p => (p tick, p peek)) = [(baseline, arithmetic)] := by decide

def winner : Policy := results.head (by intro h; have : results.length = 1 := rfl; simp [h] at this)

theorem choice (a : Action) : winner a = arithmetic := by cases a <;> rfl

theorem synthesized : results = [fun _ => arithmetic] := by
  have h : results = [winner] := rfl
  rw [h, funext choice]

theorem novel : winner ∉ training := by
  simp only [training, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h)
  · have := congrFun h peek; contradiction
  · have := congrFun h tick; contradiction

/-- A stronger result than winning this trace: no policy over these productions
can improve any resource for any finite sequence of actions. -/
theorem optimal (p : Policy) (as : List Action) :
    designs.mix.totalPrice winner as ≤ designs.mix.totalPrice p as := by
  induction as with
  | nil => exact Cost.le_refl _
  | cons a as ih =>
    rw [Family.totalPrice, Family.totalPrice]
    refine Cost.add_le_add ?_ ih
    change designs.price (winner a) a ≤ designs.price (p a) a
    rw [choice]
    intro r
    cases p a <;> cases a <;> cases r <;> decide

theorem enabled (s : MSt) (as : List Action) : Family.EnabledWorkload controller s as := by
  induction as generalizing s with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, fun t _ _ => ih t⟩

def image := compile (designs.mix.workloadCode winner work)

/-- Bound is measured in actual dispatches, not in peeks or wall time. -/
theorem fair_ticks (x : Nat → MSt) (c : Nat → Cost Res) (hs : ready (x 0))
    (runs : ∀ n, Run (designs.mix.build winner).program (x n) tick (x (n+1)) (c n))
    (n j : Nat) (hj : j < 2) : ∃ k, k < 2 ∧ (x (n+k)).mem CUR = rec j :=
  Scheduler.fair (winner tick) x c hs runs n j hj

theorem run (s : MSt) (hs : ready s) :
    ∃ t, Steps image 0 s image.length t (mk 14 3 2 0) ∧ ready t := by
  have price : designs.mix.totalPrice winner work = mk 14 3 2 0 := by apply cost_ext <;> rfl
  rw [← price]
  have win : winner ∈ results := by have eq : results = [winner] := rfl; rw [eq]; simp
  exact (Grammar.solve_compiled designs win s hs (enabled s work)).2.2

theorem baseline_cost : designs.mix.totalPrice fallback work = mk 17 6 2 0 := by
  apply cost_ext <;> rfl

end FormLang.Architecture.Synthesis.Dispatch
