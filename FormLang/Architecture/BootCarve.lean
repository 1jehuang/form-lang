import FormLang.Architecture.Synthesis
import FormLang.Sys.KCarve

/-! Synthesize the cursor load placement for the boot region allocator. The
fit label describes the input, never a compile-time assumption about a call. -/
namespace FormLang.Architecture.BootCarve
open Isa Sys KCarve Synthesis

inductive Plan where
  | eager | guarded
  deriving DecidableEq

def program : Plan → Sys Unit
  | .guarded => carve
  | .eager => do
    let left ← load (arg 1)
    let flag ← sub (arg 2) left
    let p ← load (arg 0)
    ifZero flag (do
      store (arg 3) p
      setAdd p p (arg 2)
      store (arg 0) p
      setSub left left (arg 2)
      store (arg 1) left
      setImm flag 1
      store (arg 4) flag) (do
      setImm flag 0
      store (arg 4) flag)

def spec : Spec MSt Bool where
  init := Separate
  safe := Separate
  enabled s fit := decide (s.regs 2 ≤ remaining s) = fit
  next s fit t _ := Preserved s t ∧ (if fit then Success s t else Failure s t)
  initial _ h := h
  preserve s _ t _ d _ h := by
    have same : ∀ i, i < 16 → t.regs i = s.regs i := fun i hi => h.1 i (.inl hi)
    constructor <;> simp only [same _ (by decide : 0 < 16), same _ (by decide : 1 < 16),
      same _ (by decide : 3 < 16), same _ (by decide : 4 < 16)] <;>
      first | exact d.sr | exact d.so | exact d.sf | exact d.ro | exact d.rf | exact d.oflag

def price : Plan → Bool → Cost Res
  | _, true => hitCost
  | .guarded, false => missCost
  | .eager, false => mk 7 2 1 2 0

private theorem evaluate (p : Plan) (s : MSt) (fit : Bool)
    (d : Separate s) (ha : spec.enabled s fit) :
    ∃ t c, Eval (gen (program p)) s t c ∧ spec.next s fit t c ∧ c = price p fit := by
  change decide (s.regs 2 ≤ remaining s) = fit at ha
  cases p
  · let pre : Stmt := .seq (.seq (.basic (.ld 16 1)) (.basic (.sub 17 2 16))) (.basic (.ld 18 0))
    have check : (srun pre s).regs 17 = s.regs 2 - remaining s := rfl
    have run := straight_eval pre rfl s
    cases fit
    · have hn : (srun pre s).regs 17 ≠ 0 := by
        rw [check]; exact Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_not_ge (of_decide_eq_false ha)))
      refine ⟨_, _, .seq run (.ifz_nz hn (.seq .basic .basic)), ⟨?_, rfl⟩, by apply cost_ext <;> rfl⟩
      intro i hi
      simp [pre, srun, execB, upd, show i ≠ 16 by omega, show i ≠ 17 by omega,
        show i ≠ 18 by omega]
    · have hz := check.trans (Nat.sub_eq_zero_of_le (of_decide_eq_true ha))
      refine ⟨_, _, .seq run (.ifz_z hz (.seq (.seq (.seq (.seq (.seq (.seq .basic .basic)
        .basic) .basic) .basic) .basic) .basic)), ⟨?_, ?_⟩, by apply cost_ext <;> rfl⟩
      · intro i hi
        simp [pre, srun, execB, upd, show i ≠ 16 by omega, show i ≠ 17 by omega,
          show i ≠ 18 by omega]
      · simp [arg, Success, start, remaining, pre, srun, execB, upd, d.sr, d.sf, d.rf,
          d.oflag, Ne.symm d.so, Ne.symm d.ro]
        intro j h0 h1 h3 h4
        simp [h0, h1, h3, h4]
  · cases fit
    · obtain ⟨t, he, hn⟩ := carve_miss s (Nat.lt_of_not_ge (of_decide_eq_false ha))
      exact ⟨t, _, he, hn, rfl⟩
    · obtain ⟨t, he, hn⟩ := carve_fit s d (of_decide_eq_true ha)
      exact ⟨t, _, he, hn, rfl⟩

def family : Family Plan spec id where
  build p := {
    program := fun _ => program p
    checked := by
      intro s a hs ha
      obtain ⟨t, _, he, hn, _⟩ := evaluate p s a hs ha
      exact ⟨t, _, he, hn⟩ }
  price := price
  exactCost p s a hs ha := by
    obtain ⟨t, _, he, _, rfl⟩ := evaluate p s a hs ha
    exact ⟨t, he⟩

def frontier (fit : Bool) := family.frontier fit (fun _ => true) [.eager, .guarded]
def common := (frontier true).filter fun p => (frontier false).contains p

theorem unique : common = [.guarded] := by decide

def selected := common.head (by simp [unique])
def allocator := program selected

theorem comparison : family.price selected true = family.price .eager true ∧
    Dominates (family.price selected false) (family.price .eager false) := by
  refine ⟨rfl, ?_⟩
  rw [← beats_iff]; decide

theorem allocator_exact (s : MSt) (d : Separate s) :
    let fit := decide (s.regs 2 ≤ remaining s)
    ∃ t, Steps (compile (gen allocator)) 0 s (compile (gen allocator)).length t
      (price selected fit) ∧ Preserved s t ∧ (if fit then Success s t else Failure s t) := by
  obtain ⟨t, run, hn, _⟩ := family.compiled selected s (decide (s.regs 2 ≤ remaining s)) d rfl
  exact ⟨t, run, hn⟩

end FormLang.Architecture.BootCarve
