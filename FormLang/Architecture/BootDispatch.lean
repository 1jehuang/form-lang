import FormLang.Architecture.Synthesis

/-! Production binding: compile (gen FormLang.Architecture.BootDispatch.dispatch)
under the symbol `form_dispatch`. Both peer cases use the same generator. -/
namespace FormLang.Architecture.BootDispatch
open Isa Sys Synthesis

inductive Plan where
  | reload | forward
  deriving DecidableEq

/-- Arguments: current slot, peer slot, resume token (0 retires), result slot.
Tokens are opaque. The slot-based implementation reads the selected token from
its saved context, the forwarding implementation uses the live register. -/
def program (p : Plan) : Sys Unit := do
  store (arg 0) (arg 2)
  let peer ← load (arg 1)
  match p with
  | .reload => ifZero peer (do store (arg 3) (← load (arg 0)))
                            (do store (arg 3) (← load (arg 1)))
  | .forward => ifZero peer (store (arg 3) (arg 2)) (store (arg 3) peer)

def pick (resume peer : Nat) := if peer = 0 then resume else peer

theorem retire (peer : Nat) : pick 0 peer = peer := by
  unfold pick
  split <;> simp_all

def separated (s : MSt) := s.regs 1 ≠ s.regs 0

def footprint (s t : MSt) :=
  t.mem = upd (upd s.mem (s.regs 0) (s.regs 2)) (s.regs 3)
    (pick (s.regs 2) (s.mem (s.regs 1)))

/-- `empty` labels the input, not a runtime argument. -/
def spec : Spec MSt Bool where
  init := separated
  safe := separated
  enabled s empty := (s.mem (s.regs 1) = 0 ↔ empty = true)
  next s _ t _ := footprint s t ∧ t.regs 1 = s.regs 1 ∧ t.regs 0 = s.regs 0
  initial _ h := h
  preserve _ _ _ _ hs _ hn := by unfold separated; rw [hn.2.1, hn.2.2]; exact hs

def price : Plan → Bool → Cost Res
  | .reload, true => mk 5 2 2 1
  | .reload, false => mk 6 2 2 2
  | .forward, true => mk 4 1 2 1
  | .forward, false => mk 5 1 2 2

private theorem evaluate (p : Plan) (s : MSt) (empty : Bool)
    (hs : separated s) (ha : spec.enabled s empty) :
    ∃ t c, Eval (gen (program p)) s t c ∧ spec.next s empty t c ∧ c = price p empty := by
  unfold separated at hs
  change s.mem (s.regs 1) = 0 ↔ empty = true at ha
  have pre := straight_eval (.seq (.basic (.st 0 2)) (.basic (.ld 16 1))) rfl s
  have read : (srun (.seq (.basic (.st 0 2)) (.basic (.ld 16 1))) s).regs 16 =
      s.mem (s.regs 1) := by simp [srun, execB, upd, hs]
  cases empty
  case' true =>
    have h := ha.mpr rfl
    cases p
    case' reload => refine ⟨_, _, .seq pre (.ifz_z (read.trans h) (.seq .basic .basic)), ?_⟩
    case' forward => refine ⟨_, _, .seq pre (.ifz_z (read.trans h) .basic), ?_⟩
  case' false =>
    have h : s.mem (s.regs 1) ≠ 0 := fun e => Bool.false_ne_true (ha.mp e)
    cases p
    case' reload => refine ⟨_, _, .seq pre (.ifz_nz (read ▸ h) (.seq .basic .basic)), ?_⟩
    case' forward => refine ⟨_, _, .seq pre (.ifz_nz (read ▸ h) .basic), ?_⟩
  all_goals
    refine ⟨⟨?_, rfl, rfl⟩, by apply cost_ext <;> rfl⟩
    simp [arg, footprint, pick, srun, execB, upd, h, hs]

def family : Family Plan spec id where
  build p := {
    program := fun _ => program p
    checked := by
      intro s a hs ha
      obtain ⟨t, c, he, hn, _⟩ := evaluate p s a hs ha
      exact ⟨t, c, he, hn⟩ }
  price := price
  exactCost p s a hs ha := by
    obtain ⟨t, _, he, _, rfl⟩ := evaluate p s a hs ha
    exact ⟨t, he⟩

def frontier (empty : Bool) := family.frontier empty (fun _ => true) [.reload, .forward]

def common := (frontier true).filter fun p => (frontier false).contains p

theorem unique (empty : Bool) : frontier empty = [.forward] := by cases empty <;> decide

def selected := common.head (by decide)

theorem dominates (empty : Bool) :
    Dominates (family.price selected empty) (family.price .reload empty) := by
  rw [← beats_iff]; cases empty <;> decide

def dispatch : Sys Unit := program selected

theorem dispatch_exact (s : MSt) (sep : separated s) :
    ∃ t, Steps (compile (gen dispatch)) 0 s (compile (gen dispatch)).length t
      (price selected (decide (s.mem (s.regs 1) = 0))) ∧ footprint s t := by
  obtain ⟨t, run, hn, _⟩ := family.compiled selected s (decide (s.mem (s.regs 1) = 0))
    sep (by simp [spec])
  exact ⟨t, run, hn.1⟩

theorem dispatch_isa (s : MSt) (sep : s.regs 1 ≠ s.regs 0) :
    ∃ t c, Steps (compile (gen dispatch)) 0 s (compile (gen dispatch)).length t c ∧
      t.mem = upd (upd s.mem (s.regs 0) (s.regs 2)) (s.regs 3)
        (pick (s.regs 2) (s.mem (s.regs 1))) := by
  obtain ⟨t, he, hn⟩ := dispatch_exact s sep
  exact ⟨t, _, he, hn⟩

end FormLang.Architecture.BootDispatch
