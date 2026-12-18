import FormLang.Architecture.Synthesis
import FormLang.Sys.KCarve

/-! Synthesize the cursor load placement for the boot region allocator. The
fit label describes the input, never a compile-time assumption about a call. -/
namespace FormLang.Architecture.BootCarve
open Isa Sys KCarve Synthesis

inductive Plan where
  | eager | guarded
  deriving DecidableEq

def program : Plan → Stmt
  | .guarded => carve
  | .eager => .seq (.seq checkCode (.basic (.ld 18 0))) (.ifz 17 (commitCode (.basic (.st 3 18))) noCode)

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

private theorem eager_eval (s : MSt) (fit : Bool) (d : Separate s)
    (ha : decide (s.regs 2 ≤ remaining s) = fit) :
    ∃ t c, Eval (program .eager) s t c ∧ spec.next s fit t c ∧ c = price .eager fit := by
  let checked := upd (upd s.regs 16 (remaining s)) 17 (s.regs 2 - remaining s)
  let loaded := upd checked 18 (start s)
  have pre : Eval (.seq checkCode (.basic (.ld 18 0))) s ⟨loaded, s.mem⟩
      (scost checkCode + bcost (.ld 18 0)) := .seq (.seq .basic .basic) .basic
  cases fit
  · have miss := Nat.lt_of_not_ge (of_decide_eq_false ha)
    have hn : loaded 17 ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt miss)
    refine ⟨⟨upd loaded 17 0, upd s.mem (s.regs 4) 0⟩, _,
      .seq pre (.ifz_nz hn (.seq .basic .basic)), ⟨?_, rfl⟩, by simp_cost⟩
    intro i hi
    have outside : i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert hi <;> decide
    simp only [loaded, checked, upd, outside.1, outside.2.1, outside.2.2, ite_false]
  · have hz : loaded 17 = 0 := Nat.sub_eq_zero_of_le (of_decide_eq_true ha)
    exact ⟨committed s, _, .seq pre (.ifz_z hz
      (.seq (.seq (.seq (.seq (.seq (.seq .basic .basic) .basic) .basic) .basic) .basic) .basic)),
      committed_spec s d, by simp_cost⟩

private theorem evaluate (p : Plan) (s : MSt) (fit : Bool)
    (d : Separate s) (ha : spec.enabled s fit) :
    ∃ t c, Eval (program p) s t c ∧ spec.next s fit t c ∧ c = price p fit := by
  change decide (s.regs 2 ≤ remaining s) = fit at ha
  cases p
  · exact eager_eval s fit d ha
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
    ∃ t, Steps (compile allocator) 0 s (compile allocator).length t
      (price selected fit) ∧ Preserved s t ∧ (if fit then Success s t else Failure s t) := by
  obtain ⟨t, run, hn, _⟩ := family.compiled selected s (decide (s.regs 2 ≤ remaining s)) d rfl
  exact ⟨t, run, hn⟩

end FormLang.Architecture.BootCarve
