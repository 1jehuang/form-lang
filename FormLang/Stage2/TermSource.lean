import FormLang.Stage2.TermSourceActions

/-!
The complete text of a combined term job, excluding its terminating NUL.
`parse` consumes the raw declaration bytes (LF *between* rows), not caller-
supplied names, tokens, action counts or cut points. The expansion callback
is a function of an immutable snapshot and the selector alone. This models
the algorithm in `bootstrap/parse.form`, not execution of its trie, stack,
input reader, reflection loops, or diagnostic writes on a guest machine.
-/
namespace FormLang.Stage2.TermSource
open TermKernel

/-- A name becomes visible only after both terms and the commit. -/
inductive Batch (expand : Expand) : Globals → List Bytes → List Row → List Nat → Prop where
  | nil {g} : Batch expand g [] [] []
  | cons {g line lines row rows code tail} : Line line row → row.name ∉ g →
      Declares expand g row code → Batch expand (g ++ [row.name]) lines rows tail →
      Batch expand g (line :: lines) (row :: rows) (code ++ tail)

structure Frame where
  words : List Nat
  rows : List Row
  deriving Repr

def Frame.names (f : Frame) := f.rows.map Row.name
def Frame.kinds (f : Frame) := f.rows.map Row.kind
def Frame.declared (f : Frame) := f.rows.length

def textLimit : Mode → Nat
  | .small => 131072
  | .hosted => 786432

/-- Framing independently of the executable reader. `Batch` accounts for
all LF-separated lines and the exact emitted word sequence. -/
structure Parsed (m : Mode) (expand : Expand) (text : Bytes) (f : Frame) : Prop where
  span : text ≠ [] ∧ text.length ≤ textLimit m ∧ 0 ∉ text
  declarations : f.declared ≤ 16384
  batch : Batch expand [] (text.splitOn 10) f.rows f.words.tail
  capacity : f.words.tail.length ≤ 2 * m.limit
  aligned : f.words.tail.length % 2 = 0
  wire : f.words = (f.words.tail.length / 2) :: f.words.tail

variable {expand : Expand} {g : Globals} {lines : List Bytes} {rows : List Row} {ws : List Nat}
  {m : Mode} {text : Bytes} {f : Frame}

theorem Batch.size (h : Batch expand g lines rows ws) : rows.length = lines.length := by
  induction h <;> simp_all

theorem Batch.nodup (h : Batch expand g lines rows ws) (hg : g.Nodup) :
    (g ++ rows.map Row.name).Nodup := by
  induction h with
  | nil => simpa using hg
  | @cons g _ _ row _ _ _ _ fresh _ _ ih =>
    have next : (g ++ [row.name]).Nodup := by
      refine List.nodup_append.mpr ⟨hg, by simp, ?_⟩
      intro x hx y hy e
      cases List.mem_singleton.mp hy
      exact fresh (e ▸ hx)
    simpa using ih next

theorem Batch.noEmpty (h : Batch expand g lines rows ws) : [] ∉ lines := by
  induction h with
  | nil => simp
  | @cons _ bytes _ _ _ _ _ line _ _ _ ih =>
    have ne : bytes ≠ [] := by
      intro e
      subst e
      have := readLine_iff.mpr line
      contradiction
    simp [ih, Ne.symm ne]

theorem Batch.commits (h : Batch expand g lines rows ws) (q : ExpansionOK expand) :
    TermKernel.commits ws = rows.map Row.kind := by
  induction h with
  | nil => rfl
  | cons _ _ code _ ih => rw [code.commits q, ih]; rfl

/-- Cut at an arbitrary zero-based row. Its names are precisely those of
the preceding rows, and its actions follow a complete prefix of the job. -/
theorem Batch.slot (h : Batch expand g lines rows ws) {i : Nat} {r : Row}
    (hit : rows[i]? = some r) :
    ∃ line pre own post, lines[i]? = some line ∧ Line line r ∧
      r.name ∉ g ++ (rows.take i).map Row.name ∧
      ws = pre ++ own ++ post ∧ Batch expand g (lines.take i) (rows.take i) pre ∧
      Declares expand (g ++ (rows.take i).map Row.name) r own := by
  induction h generalizing i with
  | nil => simp at hit
  | @cons g line lines row rows code tail parsed fresh generated _ ih =>
    cases i with
    | zero =>
      cases hit
      exact ⟨line, [], code, tail, rfl, parsed, by simpa, rfl, .nil, by simpa⟩
    | succ i =>
      obtain ⟨l,pre,own,post,atLine,ok,unseen,rfl,prior,actions⟩ := ih (i := i) hit
      refine ⟨l,code ++ pre,own,post,atLine,ok,by simpa using unseen,by simp,
        .cons parsed fresh generated prior,by simpa using actions⟩

/-! ## Executable top-level reader -/

private def transcribe (expand : Expand) :
    Globals → List Bytes → List Row → Buffer → Option (List Row × Buffer)
  | _, [], acc, b => some (acc.reverse,b)
  | g, line :: lines, acc, b => do
    let r ← readLine line
    if r.name ∈ g then none else
    let next ← declare expand g r b
    transcribe expand (g ++ [r.name]) lines (r :: acc) next

private theorem transcribe_iff {acc out : List Row} {b c : Buffer} :
    transcribe expand g lines acc b = some (out,c) ↔
      ∃ rs ws, Batch expand g lines rs ws ∧ out = acc.reverse ++ rs ∧
        ws.length ≤ b.free ∧ c = b.add ws := by
  induction lines generalizing g b acc with
  | nil =>
    constructor
    · intro ok
      cases ok
      exact ⟨[], [], .nil, by simp, by simp, by simp [Buffer.add]⟩
    · rintro ⟨_, _, batch, rfl, _, rfl⟩
      cases batch
      simp [transcribe, Buffer.add]
  | cons line lines ih =>
    rw [transcribe]
    constructor
    · intro ok
      obtain ⟨r, read, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok <;> try contradiction
      obtain ⟨next, emitted, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨own, actions, room, rfl⟩ := (declare_exact _ _ _ _ _).mp emitted
      obtain ⟨rs, tail, batch, rfl, remaining, rfl⟩ := ih.mp rest
      change tail.length ≤ b.free - own.length at remaining
      refine ⟨_, _, .cons (readLine_iff.mp read) ‹_› actions batch, by simp, ?_,
        (b.add_append own tail).symm⟩
      rw [List.length_append]; omega
    · rintro ⟨_, _, batch, rfl, room, rfl⟩
      cases batch with
      | @cons _ _ _ row rows code tail parsed fresh actions rest =>
        rw [List.length_append] at room
        refine Option.bind_eq_some_iff.mpr ⟨_, readLine_iff.mpr parsed, ?_⟩
        rw [ite_eq_right fresh]
        refine Option.bind_eq_some_iff.mpr ⟨b.add code,
          (declare_exact _ _ _ _ _).mpr ⟨_,actions,by omega,rfl⟩,
          ih.mpr ⟨_,_,rest,by simp,?_,b.add_append code tail⟩⟩
        change tail.length ≤ b.free - code.length
        omega

/-- `m` selects separate text and action budgets. No unconsumed byte can
follow a NUL or disappear as a trailing empty declaration. -/
def parse (m : Mode) (expand : Expand) (text : Bytes) : Option Frame := do
  if text ≠ [] ∧ text.length ≤ textLimit m ∧ 0 ∉ text then
    let lines := text.splitOn 10
    if lines.length ≤ 16384 then
      let (rows,b) ← transcribe expand [] lines [] ⟨2*m.limit,[]⟩
      let actions := b.rev.reverse
      if actions.length % 2 = 0 then some ⟨actions.length / 2 :: actions, rows⟩ else none
    else none
  else none

theorem parse_sound (ok : parse m expand text = some f) : Parsed m expand text f := by
  unfold parse at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i span bound
  obtain ⟨⟨rows,b⟩,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rs,ws,batch,rfl,room,rfl⟩ := transcribe_iff.mp read
  simp only [Buffer.add, List.append_nil, List.reverse_reverse] at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨span, by simpa [Frame.declared, batch.size], batch, room, ‹_›, rfl⟩

theorem parse_iff : parse m expand text = some f ↔ Parsed m expand text f := by
  refine ⟨parse_sound, ?_⟩
  intro p
  have bound : (text.splitOn 10).length ≤ 16384 := p.batch.size ▸ p.declarations
  let b : Buffer := ⟨2*m.limit,[]⟩
  have read : transcribe expand [] (text.splitOn 10) [] b = some (f.rows,b.add f.words.tail) :=
    transcribe_iff.mpr ⟨_,_,p.batch,rfl,p.capacity,rfl⟩
  unfold parse
  rw [ite_eq_left p.span]
  dsimp only
  rw [ite_eq_left bound, read]
  simp only [Option.bind_eq_bind, Option.bind_some, Buffer.add, b, List.append_nil,
    List.reverse_reverse, ite_eq_left p.aligned]
  exact congrArg some (congrArg (fun words => Frame.mk words f.rows) p.wire.symm)

theorem parse_none_iff : parse m expand text = none ↔ ¬∃ f, Parsed m expand text f := by
  simp only [← parse_iff]
  cases parse m expand text <;> simp

theorem parse_nul (nul : 0 ∈ text) : parse m expand text = none := by
  simp [parse, nul]

theorem parse_empty_line (empty : [] ∈ text.splitOn 10) : parse m expand text = none :=
  parse_none_iff.mpr fun ⟨_,p⟩ => p.batch.noEmpty empty

theorem parse_trailing_lf (m : Mode) (expand : Expand) (text : Bytes) :
    parse m expand (text ++ [10]) = none := by
  apply parse_empty_line
  rw [List.splitOn_append_cons_self]
  simp

theorem Parsed.nodup (p : Parsed m expand text f) : f.names.Nodup :=
  p.batch.nodup (by simp)

theorem Parsed.declared (p : Parsed m expand text f) :
    f.declared = (text.splitOn 10).length ∧ 0 < f.declared := by
  refine ⟨p.batch.size, ?_⟩
  rw [Frame.declared, p.batch.size]
  exact List.length_pos_iff.mpr (List.splitOn_ne_nil _ _)

theorem Parsed.extent (p : Parsed m expand text f) :
    ∃ count, f.words = count :: f.words.tail ∧ count ≤ m.limit ∧ f.words.tail.length = 2 * count := by
  have := p.aligned
  have := p.capacity
  exact ⟨_, p.wire, by omega, by omega⟩

theorem Parsed.commits (p : Parsed m expand text f) (q : ExpansionOK expand) :
    TermKernel.commits f.words.tail = f.kinds := p.batch.commits q

theorem Parsed.slot (p : Parsed m expand text f) {i : Nat} {r : Row} (hit : f.rows[i]? = some r) :
    ∃ line pre own post, (text.splitOn 10)[i]? = some line ∧ Line line r ∧
      r.name ∉ f.names.take i ∧ f.words.tail = pre ++ own ++ post ∧
      Batch expand [] ((text.splitOn 10).take i) (f.rows.take i) pre ∧
      Declares expand (f.names.take i) r own := by
  simpa [Frame.names] using p.batch.slot hit

/-- The verifier starts with its empty machine. No declared count or
trusted table is required: both the count and the kinds follow from the
source and the actual commit opcodes, even with quotation. -/
theorem Parsed.checked (p : Parsed m expand text f) (q : ExpansionOK expand) {ds : List Decl}
    (verified : verifyWith m f.words = .ok ds) :
    Checked ds ∧ ds.length = f.declared ∧ ds.map Decl.kind = f.kinds := by
  obtain ⟨_,checked,order⟩ := verifyWith_sound verified
  rw [p.commits q] at order
  exact ⟨checked, by simpa [Frame.kinds, Frame.declared] using congrArg List.length order, order⟩

theorem Parsed.theorem_typing (p : Parsed m expand text f) (q : ExpansionOK expand)
    {ds : List Decl} (verified : verifyWith m f.words = .ok ds)
    {i : Nat} {r : Row} (hit : f.rows[i]? = some r) (kind : r.kind = .thm) :
    ∃ d, ds[i]? = some d ∧ Typing [] d.target (.sort 0) ∧ Typing [] d.witness d.target := by
  apply verify_theorem verified
  rw [p.commits q, Frame.kinds, List.getElem?_map, hit]
  simp [kind]

end FormLang.Stage2.TermSource
