import FormLang.Stage2.RegisterGuestSafeScanPunct
import FormLang.Stage2.RegisterGuestSafetyStart

/-! # Safety of the assembler through the declaration cut

The outer loop advances the source position before any restart. A name
can finish without advancing on its delimiter, but only after consuming
at least one character. The inner induction holds that pending token's
space and handles the extra visit to its delimiter. Neither loop needs a
successful tokenization, let alone an accepted assembly. -/
namespace FormLang.Stage2.RegisterGuest.Safety
namespace Lexing

variable {s : St} {stop d : Nat}

/-- Actual test order in `classify`. Only three facts about the byte
escape this block: a delimiter is not lowercase, a digit at the root
starts a number, and a trie traversal cannot consume a space or NUL. -/
private theorem dispatch
    (delim : ¬(97 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 122) → Guard B.delimiter s)
    (digit : 48 ≤ s.regs R.ch → s.regs R.ch ≤ 57 → s.regs R.link = 5050 → Guard B.numeral s)
    (name : 32 < s.regs R.ch → Guard B.letter s) : Guard (B.classify.drop 1) s := by
  refine .branch ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro high
    have : s.regs R.ch > 122 := of_decide_eq_true high
    exact delim (by omega)
  refine .branch ⟨trivial,trivial⟩ ?_ ?_
  · intro hit
    have : s.regs R.ch ≥ 97 := of_decide_eq_true hit
    exact name (by omega)
  intro miss
  have below : ¬s.regs R.ch ≥ 97 := of_decide_eq_false miss
  have other := delim (by omega)
  refine .branch ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro hit
    have : s.regs R.ch = 95 := of_decide_eq_true hit
    exact name (by omega)
  refine .branch ⟨trivial,trivial⟩ (fun _ => other) (fun _ => ?_)
  refine .branch ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro hit
    have : s.regs R.ch ≥ 65 := of_decide_eq_true hit
    exact name (by omega)
  refine .branch ⟨trivial,trivial⟩ (fun _ => other) ?_
  intro high
  have hi : s.regs R.ch ≤ 57 := Nat.le_of_not_lt (of_decide_eq_false high)
  refine .branch ⟨trivial,trivial⟩ (fun _ => other) ?_
  intro low
  have lo : 48 ≤ s.regs R.ch := Nat.le_of_not_lt (of_decide_eq_false low)
  exact .branch ⟨trivial,trivial⟩ (fun hit => digit lo hi (of_decide_eq_true hit))
    (fun _ => .label (name (by omega)))

private structure Pending (stop : Nat) (s : St) : Prop where
  live : Live stop 3 s
  node : Node (s.regs R.heap) (s.regs R.name)
  child : s.regs R.link = s.regs R.name + 2

private theorem consume (b : Live stop d s) (link : Link (s.regs R.heap) (s.regs R.link))
    (big : 32 < s.mem (s.regs R.p))
    (tail : ∀ {t : St}, t.regs R.p = s.regs R.p+1 → Pending stop t → Guard B.classify t) :
    Guard B.letter s := by
  apply letter b.forest b.max.2.1 link
  intro t hit
  have next := b.step big hit.mono hit.limit hit.same hit.forest
  rw [← hit.p_eq,← hit.cursor] at next
  have := next.max.1
  have := next.max.2.1
  have := hit.node.2.1
  refine .assign (by reg_bounds) (.assign (by reg_bounds) (.jump ?_))
  exact tail (congrArg (· + 1) hit.p_eq) ⟨next,hit.node,rfl⟩

private theorem pending (b : Pending stop s) (tail : Restart stop (s.regs R.p)) :
    Guard B.classify s := by
  induction fuel : 655360 - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := b.live.max.1
    have child := b.child
    have ⟨lo,hi,align⟩ := b.node
    have link : Link (s.regs R.heap) (s.regs R.link) := .inr ⟨by omega,by omega,by omega⟩
    have ne : s.regs R.link ≠ 5050 := by omega
    refine .assign (by reg_bounds) (dispatch ?_ ?_ ?_)
    · intro _
      exact .no ⟨trivial,trivial⟩ (decide_eq_false ne) (name_token b.live b.node tail)
    · intro _ _ eq; exact (ne eq).elim
    · intro big
      refine consume b.live link big ?_
      intro t step next
      change t.regs R.p = s.regs R.p + 1 at step
      have := next.live.max.1
      exact ih (655360 - t.regs R.p) (by omega) next (tail.later (by omega)) rfl

private theorem fresh (decl : DeclCut) (b : Live stop 0 s) (root : s.regs R.link = 5050)
    (tail : Restart stop (s.regs R.p+1)) : Guard B.classify s := by
  have := b.max.1
  refine .assign (by reg_bounds) (dispatch ?_ ?_ ?_)
  · intro other
    exact .yes ⟨trivial,trivial⟩ (decide_eq_true root) (punctuation decl b rfl other tail)
  · intro lo hi _
    exact digits b rfl lo hi tail
  · intro big
    refine consume b (.inl root) big ?_
    intro t step next
    exact pending next (tail.later (Nat.le_of_eq step.symm))

private theorem loop (decl : DeclCut) (b : Live stop 0 s) : Guard B.scan s := by
  induction fuel : 655360 - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .assign trivial (.label (fresh decl b rfl ?_))
    intro t progress next
    change s.regs R.p + 1 ≤ t.regs R.p at progress
    have := next.max.1
    exact ih (655360 - t.regs R.p) (by omega) next rfl

end Lexing

/-- All reachable instructions of the lexer are guarded from arbitrary
initial named state. `decl` handles the rest of this same guest. -/
theorem scan (decl : DeclCut) (s : St) : Guard B.entry s := start (Lexing.loop decl) s

end FormLang.Stage2.RegisterGuest.Safety
