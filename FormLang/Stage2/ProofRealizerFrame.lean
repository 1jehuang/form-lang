import FormLang.Stage2.ProofTerms
import FormLang.Stage2.TermSourceQuote

/-!
Bindings checked before the term kernel runs. `preflight` is just the
source and counted action comparison from `ProofTerms.check`. In particular
it can succeed on ill-typed input. The size, opcode and declaration-count
checks of `term_frame` in `bootstrap/proofs.form` follow from this binding
and the source plan, not from a premise about any checker result.
-/
namespace FormLang.Stage2.ProofTerms
open TermKernel TermSource
open TermQuote (Snapshot expand)
open ProofSource (Plan Planned)

def preflight (large : Bool) (s : Snapshot) (ds : Lines) : Option Bytes → Bool
  | none => ds.isEmpty
  | some w => !ds.isEmpty && (parse (mode large) (expand s) (text ds)).any (fun f => f.words == w)

structure SourceFrame (large : Bool) (s : Snapshot) (ds : Lines) (w : Bytes) (f : Frame) : Prop where
  present : ds ≠ []
  source : Parsed (mode large) (expand s) (text ds) f
  frame : f.words = w

variable {large : Bool} {s : Snapshot} {ds : Lines} {raw : Option Bytes} {w : Bytes} {f : Frame}
  {p : Plan} {imp root : Bytes}

theorem preflight_none_iff : preflight large s ds none = true ↔ ds = [] := List.isEmpty_iff

theorem preflight_some_iff : preflight large s ds (some w) = true ↔
    ∃ f, SourceFrame large s ds w f := by
  rw [preflight,Bool.and_eq_true,Option.any_eq_true]
  simp [parse_iff]
  constructor
  · rintro ⟨ne,f,parsed,same⟩; exact ⟨f,ne,parsed,same⟩
  · rintro ⟨f,ne,parsed,same⟩; exact ⟨ne,f,parsed,same⟩

/-- Exact factorization. All verification, including the profile-dependent
budget, remains in the second conjunct. No job means no frame at all. -/
theorem check_split : check large s ds raw = true ↔ preflight large s ds raw = true ∧
    ∀ w ∈ raw, ∃ table, verifyWith (mode large) w = .ok table := by
  rw [check_iff]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨f,table,run⟩)
    · exact ⟨rfl, by simp⟩
    · rw [run.frame]
      refine ⟨preflight_some_iff.mpr ⟨f,run.present,run.source,rfl⟩,?_⟩
      intro w hit
      cases Option.some.inj hit
      exact ⟨table,run.verified⟩
  · rintro ⟨ready,verified⟩
    cases raw with
    | none => exact .inl ⟨preflight_none_iff.mp ready,rfl⟩
    | some w =>
      obtain ⟨f,ne,parsed,rfl⟩ := preflight_some_iff.mp ready
      obtain ⟨table,ok⟩ := verified _ rfl
      exact .inr ⟨f,table,ne,rfl,parsed,ok⟩

/-- Exactly the driver's scan: test an opcode, skip its operand. -/
inductive Opcodes : List Nat → Prop where
  | nil : Opcodes []
  | pair {op arg tail} : op ≤ 8 → Opcodes tail → Opcodes (op :: arg :: tail)

private theorem Opcodes.append {a b} (h : Opcodes a) (k : Opcodes b) : Opcodes (a ++ b) := by
  induction h with
  | nil => exact k
  | pair le _ ih => exact .pair le ih

private theorem encoded (t : Term) : Opcodes (TermQuote.encode t) := by
  induction t with
  | sort | var => exact .pair (by decide) .nil
  | pi _ _ a b | lam _ _ a b =>
    exact .append (.append (.append a (.pair (by decide) .nil)) b) (.pair (by decide) .nil)
  | app _ _ a b => exact .append (.append a b) (.pair (by decide) .nil)

private theorem emitted_bounds {g scope e ws} (h : Emits (expand s) g scope e ws) : Opcodes ws := by
  induction h with
  | ident hit => cases hit <;> exact .pair (by decide) .nil
  | sort => exact .pair (by decide) .nil
  | reflect ok => rw [(TermQuote.expand_iff.mp ok).2]; exact encoded _
  | paren _ ih => exact ih
  | app _ _ a b => exact .append (.append a b) (.pair (by decide) .nil)
  | @bind _ k _ _ _ _ _ _ _ a b =>
    exact .append (.append (.append a (.pair (by decide) .nil)) b) (.pair (by cases k <;> decide) .nil)

private theorem batch_bounds {g ls rs ws} (h : Batch (expand s) g ls rs ws) : Opcodes ws := by
  induction h with
  | nil => exact .nil
  | @cons _ _ _ r _ _ _ _ _ code _ ih =>
    cases code with
    | mk a b =>
      have le : r.kind.opcode ≤ 8 := by cases r.kind <;> decide
      exact .append (.append (.append (emitted_bounds a) (emitted_bounds b)) (.pair le .nil)) ih

/-- These are checks on the job heading and parser output. `pairs` counts
wire actions, not declarations. The large text budget (786432) is *not*
the hosted action cap (524288). -/
theorem SourceFrame.guards (h : SourceFrame large s (lines p) w f) (ok : Planned large imp root p) :
    f.names = (lines p).map ProofSource.Decl.name ∧ f.declared = (lines p).length ∧
    3 ≤ w.length ∧ w.length ≤ 1048577 ∧ Opcodes w.tail ∧
    commits w.tail = f.kinds ∧ (commits w.tail).length = (lines p).length ∧
    ∃ pairs, w = pairs :: w.tail ∧ pairs ≤ (mode large).limit ∧ pairs ≤ 524288 ∧
      pairs ≤ ProofJobs.budget large ∧ pairs + pairs + 1 = w.length := by
  rw [← h.frame]
  have names := h.source.reported h.present ok.term_lines.1 ok.term_lines.2
  have declared : f.declared = (lines p).length := by
    simpa only [Frame.names,Frame.declared,List.length_map] using congrArg List.length names
  have order := h.source.commits (snapshotOK s)
  have count : (commits f.words.tail).length = (lines p).length := by
    rw [order,Frame.kinds,List.length_map]; exact declared
  obtain ⟨n,wire,cap,size⟩ := h.source.extent
  have len := congrArg List.length wire
  rw [List.length_cons] at len
  have pos : 0 < n := by
    have ne : f.words.tail ≠ [] := by
      intro empty
      rw [empty] at count
      exact h.present (List.length_eq_zero_iff.mp count.symm)
    have := List.length_pos_iff.mpr ne
    omega
  have bounds : (mode large).limit ≤ 524288 ∧ (mode large).limit ≤ ProofJobs.budget large := by
    cases large <;> decide
  exact ⟨names,declared,by omega,by omega,batch_bounds h.source.batch,order,count,
    n,wire,cap,Nat.le_trans cap bounds.1,Nat.le_trans cap bounds.2,by omega⟩

end FormLang.Stage2.ProofTerms
