import FormLang.Runtime
import FormLang.Levenshtein.Vertical

/-!
# Whole-fragment release for the AVX2 Myers vertical update

Scope: a predecoded inline register block, NOT a SysV callable, an ELF or
an entire edit-distance loop. Execution terminates by reaching the exact
end of the supplied block. The host supplies executable immutable bytes,
legal entry at byte zero, enabled AVX2 and OS state and normal completion.
Only the 16 YMM register projections are observed. Caller setup, instruction
fetch and continuation are outside this contract. Unsupported blocks are
rejected before execution. No accepted operation has a data-memory operand.

The two resource objectives are static instruction count and encoding size.
Timing functions range over *all* assignments, including adversarial ones.
There is deliberately no cycle-minimum claim or platform approval here.
-/
namespace FormLang.Levenshtein.VerticalRelease
open Hardware.RegisterFile Hardware.Avx2Logic Hardware.LogicBlock FormLang.Runtime Vertical

abbrev Input := { s : Vectors // Valid s }
structure World where
  features : Features
  time : Input → Artifact → Nat

def allowed (w : World) := enabled w.features = true

def exampleWorld : World := ⟨⟨true,true,true,true,true,true⟩, fun _ _ => 0⟩

abbrev profile (w : World) : Profile where
  Case := Input
  nonempty := ⟨⟨fun _ _ => 0, fun _ => by change (0 : Word) &&& 0 = 0; decide⟩⟩
  correct bs := ∃ ops, parse bs = some ops
  cycles := w.time

/-- Bad encodings are excluded by profile.correct, not by the cost function. -/
def bill (bs : Artifact) : Resource → Nat
  | .instructions => ((parse bs).getD []).length
  | .bytes => bs.length

/-- Specification of a whole block by a sequence of register transitions.
    The instruction decoder and VEX register semantics are trusted scope
    definitions. The reference does not invoke the candidate or its generator. -/
def referenceView (w : World) : WorldView Resource where
  profile := profile w
  behaves i bs := ∃ ops, parse bs = some ops ∧ Result i.val (ops.foldl effect i.val)
  cost _ := bill
  body _ := bill
  glue _ _ _ := 0
  boundaryOK i bs := ∃ ops, parse bs = some ops ∧
    ∀ r : Reg, r ≠ 0 → r ≠ 1 → ops.foldl effect i.val r = i.val r
  addressLimit := 2^64
  attempted _ _ _ := False

abbrev policy : ReleaseContract where
  World := World
  allowed := allowed
  consistent := ⟨exampleWorld, rfl⟩
  profile := profile
  Metric := Resource
  metricsNonempty := ⟨.bytes⟩
  behaves w i bs := ∃ t, run w.features bs i.val = some t ∧ Result i.val t
  cost _ _ := bill
  body _ _ := bill
  glue _ _ _ _ := 0
  boundaryOK w i bs := ∃ t, run w.features bs i.val = some t ∧
    ∀ r : Reg, r ≠ 0 → r ≠ 1 → t r = i.val r
  addressLimit _ := 2^64
  attempted _ _ _ _ := False
  runtimeMinimum := false
  reference v := ∃ w, allowed w ∧ referenceView w = v

private theorem run_iff (w : World) (hw : allowed w) (bs : Bytes) (s : Vectors)
    (P : Vectors → Prop) : (∃ t, run w.features bs s = some t ∧ P t) ↔
      ∃ ops, parse bs = some ops ∧ P (ops.foldl effect s) := by
  unfold allowed at hw
  cases h : parse bs <;> simp [run, hw, h]

/-- Equality of the complete scoped observations, on all inputs and bytes. -/
theorem view_exact (w : World) (hw : allowed w) : policy.view w = referenceView w := by
  have behavior : policy.behaves w = (referenceView w).behaves := by
    funext i bs
    exact propext (run_iff w hw bs i.val (Result i.val))
  have boundary : policy.boundaryOK w = (referenceView w).boundaryOK := by
    funext i bs
    exact propext (run_iff w hw bs i.val (fun t =>
      ∀ r : Reg, r ≠ 0 → r ≠ 1 → t r = i.val r))
  unfold ReleaseContract.view
  rw [behavior,boundary]
  rfl

theorem exact_scope : policy.Exact := by
  intro v
  change (∃ w, allowed w ∧ referenceView w = v) ↔ ∃ w, allowed w ∧ policy.view w = v
  exact ⟨fun ⟨w,hw,h⟩ => ⟨w,hw,(view_exact w hw).trans h⟩,
    fun ⟨w,hw,h⟩ => ⟨w,hw,(view_exact w hw).symm.trans h⟩⟩

theorem admitted (w : World) (hw : allowed w) (ops : List Op) (ok : Vertical.Correct ops) :
    policy.Correct w (assemble ops) := by
  refine ⟨⟨ops, roundtrip_block ops⟩, ?_, fun _ _ h => False.elim h⟩
  intro i
  exact ⟨_, run_assembled w.features hw ops i.val, ok i.val i.property⟩

theorem minimum_cost (w : World) (hw : allowed w) (bs : Artifact)
    (hb : policy.Functional w bs) (m : Resource) : bill bytes m ≤ bill bs m := by
  obtain ⟨ops,h⟩ := hb.1
  have spec : Vertical.Correct ops := by
    intro s valid
    obtain ⟨other,ho,correct⟩ := (run_iff w hw bs s (Result s)).mp (hb.2 ⟨s,valid⟩)
    rw [h] at ho
    exact Option.some.inj ho ▸ correct
  obtain ⟨hi,hb⟩ := floors bs ops h spec
  cases m with
  | instructions =>
    rw [bill, bill, generated, roundtrip_block, h]
    exact hi
  | bytes => exact hb

theorem certificate : Released policy bytes where
  hardwareExact := exact_scope
  correct := by
    intro w hw
    rw [generated]
    exact admitted w hw code correct
  pareto := fun w hw _ b h _ m => Nat.not_lt_of_ge (minimum_cost w hw b ⟨h.1,h.2.1⟩ m)
  boundary := by
    intro w hw i
    obtain ⟨t,ht,_,frame⟩ := executed w.features hw i.val i.property
    exact ⟨t,ht,frame⟩
  accounted := by intros; rfl
  runtime := by intro h; contradiction
  safetyFree := fun _ _ b hb => ⟨b, ⟨hb.1,hb.2,fun _ _ h => False.elim h⟩,
    fun _ _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

/-- Even a functionally harmless instruction invalidates the cost certificate. -/
theorem reject_padding : ¬ Released policy (assemble (⟨.bor,3,3,3⟩ :: code)) := by
  let i : Input := ⟨fun _ _ => 0, fun _ => by change (0 : Word) &&& 0 = 0; decide⟩
  apply rejectsDominated exampleWorld (show allowed exampleWorld from rfl) i
    (certificate.correct exampleWorld rfl)
  · intro m; cases m <;> decide
  · exact ⟨.bytes, by decide⟩

/-- A timing claim cannot be obtained by merely changing the objective.
    An allowed timing assignment can favor the longer correct contender. -/
theorem no_runtime_upgrade : ¬ Released {policy with runtimeMinimum := true} bytes := by
  intro h
  let w : World := { exampleWorld with time := fun _ bs => if bs.length = 12 then 2 else 1 }
  let i : Input := ⟨fun _ _ => 0, fun _ => by change (0 : Word) &&& 0 = 0; decide⟩
  have legal := admitted w (by rfl) _ longer
  have bound := h.runtime rfl w (by rfl) i _ legal
  exact (show ¬ (2 : Nat) ≤ 1 by decide) bound

end FormLang.Levenshtein.VerticalRelease
