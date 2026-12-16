import FormLang.Stage2.TermSourceQuote

/-! A single aligned slice for a selector does not distinguish repeated
uses of the same atom. Keep the target and witness occurrences in source
order, with disjoint action ranges inside the selected declaration. -/
namespace FormLang.Stage2.TermSource
open TermKernel
open TermQuote (Snapshot expand)

def Expr.selectors : Expr → List Nat
  | .ident _ | .sort _ => []
  | .reflect j => [j]
  | .paren a => a.selectors
  | .app a b | .bind _ _ a b => a.selectors ++ b.selectors

def Row.selectors (r : Row) := r.target.selectors ++ r.witness.selectors

/-- Skip ordinary pairs, but consume a whole expansion for each occurrence. -/
inductive Chunks (s : Snapshot) : List Nat → List Nat → Prop where
  | nil : Chunks s [] []
  | pair {js ws} (op arg : Nat) : Chunks s js ws → Chunks s js (op :: arg :: ws)
  | quote {j js code ws} : expand s j = some code → Chunks s js ws →
      Chunks s (j :: js) (code ++ ws)

variable {s : Snapshot} {g : Globals} {scope : Scope} {e : Expr} {r : Row}
  {ws js tail left right : List Nat} {i j : Nat}

theorem Occurs.selector (h : Occurs j e) : j ∈ e.selectors := by
  induction h <;> simp_all [Expr.selectors]

private theorem Emits.chunks (h : Emits (expand s) g scope e ws) (rest : Chunks s js tail) :
    Chunks s (e.selectors ++ js) (ws ++ tail) := by
  induction h generalizing js tail with
  | ident hit => cases hit <;> exact .pair _ _ rest
  | sort => exact .pair _ _ rest
  | reflect ok => exact .quote ok rest
  | paren _ ih => exact ih rest
  | app _ _ fn arg =>
    simp only [Expr.selectors, List.append_assoc]
    exact fn (arg (.pair _ _ rest))
  | bind _ _ dom body =>
    simp only [Expr.selectors, List.append_assoc]
    exact dom (.pair _ _ (body (.pair _ _ rest)))

theorem Declares.chunks (h : Declares (expand s) g r ws) : Chunks s r.selectors ws := by
  cases h with
  | mk a b =>
    have q := a.chunks (b.chunks (.pair r.kind.opcode 0 .nil))
    simpa only [Row.selectors, List.append_nil, List.append_assoc] using q

theorem Chunks.aligned (h : Chunks s js ws) : ws.length % 2 = 0 := by
  induction h with
  | nil => rfl
  | pair => simp only [List.length_cons]; omega
  | quote ok _ _ => have := TermQuote.expand_aligned ok; rw [List.length_append]; omega

/-- Cutting at an arbitrary occurrence leaves all earlier and later
occurrences on opposite sides of the selected expansion. -/
theorem Chunks.cut (h : Chunks s js ws) (pos : js = left ++ j :: right) :
    ∃ pre code post, ws = pre ++ code ++ post ∧ Chunks s left pre ∧
      expand s j = some code ∧ Chunks s right post := by
  induction h generalizing left with
  | nil => simp at pos
  | pair op arg _ ih =>
    obtain ⟨pre,code,post,rfl,l,ok,r⟩ := ih pos
    exact ⟨op :: arg :: pre,code,post,rfl,.pair op arg l,ok,r⟩
  | @quote k ks code ws ok rest ih =>
    cases left with
    | nil => cases pos; exact ⟨[],code,ws,rfl,.nil,ok,rest⟩
    | cons n ns =>
      obtain ⟨rfl,eq⟩ := List.cons.inj pos
      obtain ⟨pre,mid,post,rfl,l,hit,r⟩ := ih eq
      exact ⟨code ++ pre,mid,post,by simp,.quote ok l,hit,r⟩

variable {m : Mode} {text : Bytes} {f : Frame}

/-- The cut is in this very row, not merely somewhere in the job. The
recovered cells are the original counted span, including payload words
before unpacking. The reservation starts at the actual global pair offset. -/
def QuotedAt (m : Mode) (s : Snapshot) (f : Frame) (i : Nat) (r : Row)
    (left : List Nat) (j : Nat) (right : List Nat) : Prop :=
    TermQuote.Ready s j ∧ ∃ before pre code post after,
      f.words.tail = before ++ (pre ++ code ++ post) ++ after ∧
      TermKernel.commits before = f.kinds.take i ∧
      Declares (expand s) (f.names.take i) r (pre ++ code ++ post) ∧
      Chunks s left pre ∧ Chunks s right post ∧ (before ++ pre).length % 2 = 0 ∧
      expand s j = some code ∧ code ≠ [] ∧ TermQuote.decode code = some (TermQuote.quoted s j) ∧
      TermQuote.reserve m.limit ((before ++ pre).length / 2) (TermQuote.width j)
        (TermQuote.rows s j) = some ((before ++ pre).length / 2 + code.length / 2) ∧
      TermQuote.recover j code = some (s.span j) ∧
      ((TermQuote.decode code).bind (TermQuote.interpret List.cons [])).map List.flatten =
        some (TermQuote.fields s j)

theorem Parsed.occurrence (p : Parsed m (expand s) text f) (hit : f.rows[i]? = some r)
    (pos : r.selectors = left ++ j :: right) : QuotedAt m s f i r left j right := by
  obtain ⟨_,before,_,after,_,_,_,split,prior,decl⟩ := p.slot hit
  obtain ⟨pre,code,post,rfl,l,ok,r⟩ := decl.chunks.cut pos
  have q := snapshotOK s
  have decoded := TermQuote.decode_expand ok
  have nonempty : code ≠ [] := by intro empty; rw [empty] at decoded; contradiction
  refine ⟨(TermQuote.expand_iff.mp ok).1,before,pre,code,post,after,split,?_,decl,l,r,?_,ok,
    nonempty,decoded,(TermQuote.reserve_expand ok).mpr ⟨rfl,?_⟩,
    TermQuote.recover_expand ok,TermQuote.fields_expand ok⟩
  · simpa [Frame.kinds] using prior.commits q
  · have := prior.aligned q
    have := l.aligned
    rw [List.length_append]; omega
  · have cap := p.capacity
    rw [split] at cap
    simp only [List.length_append] at cap ⊢
    omega

end FormLang.Stage2.TermSource
