import FormLang.Architecture.Synthesis

/-! Reference plans for KernelDispatch.form. The selected plan must match
the Form image under the symbol `form_dispatch` in both peer cases. -/
namespace FormLang.Architecture.BootDispatch
open Isa Sys Synthesis

inductive Plan where
  | reload | forward
  deriving DecidableEq

/-- Arguments: current slot, peer slot, resume token (0 retires), result slot.
Tokens are opaque. The slot-based implementation reads the selected token from
its saved context, the forwarding implementation uses the live register. -/
def program (p : Plan) : Stmt :=
  .seq (.seq (.basic (.st 0 2)) (.basic (.ld 16 1)))
    (match p with
    | .reload => .ifz 16 (.seq (.basic (.ld 17 0)) (.basic (.st 3 17)))
                          (.seq (.basic (.ld 18 1)) (.basic (.st 3 18)))
    | .forward => .ifz 16 (.basic (.st 3 2)) (.basic (.st 3 16)))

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
    ∃ t c, Eval (program p) s t c ∧ spec.next s empty t c ∧ c = price p empty ∧
      (p = .forward → t.regs = upd s.regs 16 (s.mem (s.regs 1))) := by
  unfold separated at hs
  change s.mem (s.regs 1) = 0 ↔ empty = true at ha
  -- Both plans save the current token, then read the distinct peer slot.
  let saved := upd s.mem (s.regs 0) (s.regs 2)
  let regs := upd s.regs 16 (saved (s.regs 1))
  have pre : Eval (.seq (.basic (.st 0 2)) (.basic (.ld 16 1))) s ⟨regs, saved⟩
      (bcost (.st 0 2) + bcost (.ld 16 1)) := .seq .basic .basic
  have peer : saved (s.regs 1) = s.mem (s.regs 1) := ite_eq_right hs
  have forward : regs = upd s.regs 16 (s.mem (s.regs 1)) := congrArg (upd s.regs 16) peer
  cases empty
  case true =>
    have zero := ha.mpr rfl
    have branch : regs 16 = 0 := peer.trans zero
    have chosen : pick (s.regs 2) (s.mem (s.regs 1)) = s.regs 2 := ite_eq_left zero
    cases p
    · have current : saved (s.regs 0) = s.regs 2 := ite_eq_left rfl
      exact ⟨_, _, .seq pre (.ifz_z branch (.seq .basic .basic)),
        ⟨congrArg (upd saved (s.regs 3)) (current.trans chosen.symm), rfl, rfl⟩, by simp_cost, nofun⟩
    · exact ⟨_, _, .seq pre (.ifz_z branch .basic),
        ⟨congrArg (upd saved (s.regs 3)) chosen.symm, rfl, rfl⟩, by simp_cost, fun _ => forward⟩
  case false =>
    have live : s.mem (s.regs 1) ≠ 0 := fun e => Bool.false_ne_true (ha.mp e)
    have branch : regs 16 ≠ 0 := fun z => live (peer.symm.trans z)
    have chosen : pick (s.regs 2) (s.mem (s.regs 1)) = s.mem (s.regs 1) := ite_eq_right live
    have result := congrArg (upd saved (s.regs 3)) (peer.trans chosen.symm)
    cases p
    · exact ⟨_, _, .seq pre (.ifz_nz branch (.seq .basic .basic)),
        ⟨result, rfl, rfl⟩, by simp_cost, nofun⟩
    · exact ⟨_, _, .seq pre (.ifz_nz branch .basic),
        ⟨result, rfl, rfl⟩, by simp_cost, fun _ => forward⟩

def family : Family Plan spec id where
  build p := {
    program := fun _ => program p
    checked := by
      intro s a hs ha
      obtain ⟨t, c, he, hn, _⟩ := evaluate p s a hs ha
      exact ⟨t, c, he, hn⟩ }
  price := price
  exactCost p s a hs ha := by
    obtain ⟨t, _, he, _, rfl, _⟩ := evaluate p s a hs ha
    exact ⟨t, he⟩

def frontier (empty : Bool) := family.frontier empty (fun _ => true) [.reload, .forward]

def common := (frontier true).filter fun p => (frontier false).contains p

theorem unique (empty : Bool) : frontier empty = [.forward] := by cases empty <;> decide

def selected := common.head (by decide)

theorem dominates (empty : Bool) :
    Dominates (family.price selected empty) (family.price .reload empty) := by
  rw [← beats_iff]; cases empty <;> decide

def dispatch : Stmt := program selected

private theorem selected_forward : selected = .forward := by decide

theorem selected_eval (s : MSt) (sep : separated s) :
    ∃ t, Eval dispatch s t (price selected (decide (s.mem (s.regs 1) = 0))) ∧
      footprint s t ∧ separated t ∧ t.regs = upd s.regs 16 (s.mem (s.regs 1)) := by
  let empty := decide (s.mem (s.regs 1) = 0)
  have enabled : spec.enabled s empty := by simp [spec, empty]
  obtain ⟨t, c, ev, post, rfl, regs⟩ := evaluate selected s empty sep enabled
  exact ⟨t, ev, post.1, spec.preserve _ _ _ _ sep enabled post, regs selected_forward⟩

theorem dispatch_exact (s : MSt) (sep : separated s) :
    ∃ t, Steps (compile dispatch) 0 s (compile dispatch).length t
      (price selected (decide (s.mem (s.regs 1) = 0))) ∧ footprint s t := by
  obtain ⟨t, run, hn, _⟩ := family.compiled selected s (decide (s.mem (s.regs 1) = 0))
    sep (by simp [spec])
  exact ⟨t, run, hn.1⟩

theorem dispatch_isa (s : MSt) (sep : s.regs 1 ≠ s.regs 0) :
    ∃ t c, Steps (compile dispatch) 0 s (compile dispatch).length t c ∧
      t.mem = upd (upd s.mem (s.regs 0) (s.regs 2)) (s.regs 3)
        (pick (s.regs 2) (s.mem (s.regs 1))) := by
  obtain ⟨t, he, hn⟩ := dispatch_exact s sep
  exact ⟨t, _, he, hn⟩

end FormLang.Architecture.BootDispatch
