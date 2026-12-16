import FormLang.Stage2.TermSourceKernel
import FormLang.Stage2.TermQuote

/-!
Instantiate both quotation interfaces with the shipped image, source and
payload folds. The input snapshot represents the three counted spans, not a
proof that a driver populated those spans with any particular artifact.
-/
namespace FormLang.Stage2.TermSource
open TermKernel

theorem snapshotOK (snap : TermQuote.Snapshot) : ExpansionOK (TermQuote.expand snap) :=
  ⟨TermQuote.expand_aligned, TermQuote.commits_expand⟩

theorem snapshotRealizes (snap : TermQuote.Snapshot) :
    Realizes (TermQuote.expand snap) (TermQuote.quoted snap) :=
  TermQuote.run_expand

/-- A quote occurrence in the parsed syntax. Binder names and declaration
names cannot be confused with reflection tokens. -/
inductive Occurs (i : Nat) : Expr → Prop where
  | here : Occurs i (.reflect i)
  | paren {t} : Occurs i t → Occurs i (.paren t)
  | fn {f x} : Occurs i f → Occurs i (.app f x)
  | arg {f x} : Occurs i x → Occurs i (.app f x)
  | domain {k n a b} : Occurs i a → Occurs i (.bind k n a b)
  | body {k n a b} : Occurs i b → Occurs i (.bind k n a b)

/-- The actual slice starts on an action boundary. -/
def QuoteChunk (expand : Expand) (i : Nat) (actions : List Nat) : Prop :=
  ∃ pre code post, actions = pre ++ code ++ post ∧ pre.length % 2 = 0 ∧ expand i = some code

variable {expand : Expand} {i : Nat} {ws : List Nat} {g : Globals}

private theorem QuoteChunk.append (h : QuoteChunk expand i ws) (tail : List Nat) :
    QuoteChunk expand i (ws ++ tail) := by
  obtain ⟨pre,code,post,rfl,aligned,ok⟩ := h
  exact ⟨pre,code,post ++ tail,by simp,aligned,ok⟩

private theorem QuoteChunk.prepend (h : QuoteChunk expand i ws) {front : List Nat}
    (aligned : front.length % 2 = 0) : QuoteChunk expand i (front ++ ws) := by
  obtain ⟨pre,code,post,rfl,even,ok⟩ := h
  exact ⟨front ++ pre,code,post,by simp,by rw [List.length_append]; omega,ok⟩

theorem Emits.quoteChunk {s e} (h : Emits expand g s e ws) (q : ExpansionOK expand)
    (occ : Occurs i e) : QuoteChunk expand i ws := by
  induction h with
  | ident | sort => cases occ
  | reflect ok => cases occ; exact ⟨[],_,[],by simp,rfl,ok⟩
  | paren _ ih => cases occ; exact ih ‹_›
  | app f _ left right =>
    cases occ with
    | fn h => exact ((left h).append _).append _
    | arg h => exact ((right h).prepend (f.aligned q)).append _
  | bind dom _ left right =>
    cases occ with
    | domain h => exact (((left h).append _).append _).append _
    | body h =>
      have := dom.aligned q
      exact ((right h).prepend (by simp; omega)).append _

theorem Declares.quoteChunk {row} (h : Declares expand g row ws) (q : ExpansionOK expand)
    (occ : Occurs i row.target ∨ Occurs i row.witness) : QuoteChunk expand i ws := by
  cases h with
  | mk a b =>
    rcases occ with left | right
    · exact ((a.quoteChunk q left).append _).append _
    · exact ((b.quoteChunk q right).prepend (a.aligned q)).append _

variable {m : Mode} {snap : TermQuote.Snapshot} {text : Bytes} {f : Frame} {row : Row}

/-- A successful parse alone implies the guards for every requested
snapshot, the budget for every internal charge of its fold, and an aligned
slice whose ordinary decoded syntax recovers the exact input fields. -/
theorem Parsed.quoted (p : Parsed m (TermQuote.expand snap) text f) (hit : f.rows[i]? = some row)
    {j : Nat} (occ : Occurs j row.target ∨ Occurs j row.witness) :
    TermQuote.Ready snap j ∧ ∃ pre code post,
      f.words.tail = pre ++ code ++ post ∧ pre.length % 2 = 0 ∧
      TermQuote.expand snap j = some code ∧
      TermQuote.reserve m.limit (pre.length / 2) (TermQuote.width j) (TermQuote.rows snap j) =
        some (pre.length / 2 + code.length / 2) ∧
      ((TermQuote.decode code).bind (TermQuote.interpret List.cons [])).map List.flatten =
        some (TermQuote.fields snap j) := by
  obtain ⟨_,before,own,after,_,_,_,eq,prior,decl⟩ := p.slot hit
  have q := snapshotOK snap
  have chunk := ((decl.quoteChunk q occ).prepend (prior.aligned q)).append after
  rw [← eq] at chunk
  obtain ⟨pre,code,post,split,aligned,expanded⟩ := chunk
  refine ⟨(TermQuote.expand_iff.mp expanded).1,pre,code,post,split,aligned,expanded,
    (TermQuote.reserve_expand expanded).mpr ⟨rfl,?_⟩, TermQuote.fields_expand expanded⟩
  have cap := p.capacity
  rw [split, List.length_append, List.length_append] at cap
  omega

/-- No assumptions on an expansion callback, externally supplied syntax,
annotations, global bindings or derivations. A successful decoded kernel
run certifies the actual elaborated source operands at every table slot. -/
theorem Parsed.snapshot (p : Parsed m (TermQuote.expand snap) text f) {ds : List Decl}
    (verified : verifyWith m f.words = .ok ds) (hit : f.rows[i]? = some row) :
    ∃ d, ds[i]? = some d ∧ Elaborated (TermQuote.quoted snap) (f.names.take i) (ds.take i) row d :=
  p.elaborated (snapshotOK snap) (snapshotRealizes snap) verified hit

end FormLang.Stage2.TermSource
