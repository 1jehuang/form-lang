import FormLang.Stage2.TermSourceKernel

/-!
Explicit rejections of malformed or ill-scoped source, and the meaning of a
kernel failure on parsed input. A parsed declaration always ends in its own
commit. Hence a failure index names the first failing source row, never a
spurious finish error after all rows. No claim about which diagnostic the
parser prints for multiply malformed input.
-/
namespace FormLang.Stage2.TermSource
open TermKernel

variable {expand : Expand} {g : Globals} {scope : Scope} {e : Expr} {ws : List Nat}
  {m : Mode} {text line : Bytes} {f : Frame} {i j : Nat} {row : Row}

/-- Exactly the non-resource prerequisites for the action construction of
an already parsed tree. Global visibility does not grow inside a row. -/
def Available (expand : Expand) (g : Globals) : Scope → Expr → Prop
  | s, .ident n => some n ∈ s ∨ n ∈ g
  | _, .sort _ => True
  | _, .reflect i => (expand i).isSome
  | s, .paren t => Available expand g s t
  | s, .app a b => Available expand g s a ∧ Available expand g s b
  | s, .bind _ name a b => Available expand g s a ∧ Available expand g (name :: s) b

theorem available_iff : Available expand g scope e ↔ ∃ ws, Emits expand g scope e ws := by
  constructor
  · induction e generalizing scope with
    | ident n =>
      intro h
      cases hit : resolve g scope n with
      | some words => exact ⟨_,.ident (resolve_iff.mp hit)⟩
      | none =>
        obtain ⟨miss,unknown⟩ := resolve_none_iff.mp hit
        exact (h.elim miss unknown).elim
    | sort => exact fun _ => ⟨_,.sort⟩
    | reflect =>
      intro h
      obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp h
      exact ⟨_,.reflect ok⟩
    | paren _ ih => intro h; obtain ⟨_,ok⟩ := ih h; exact ⟨_,.paren ok⟩
    | app _ _ left right =>
      intro h
      obtain ⟨_,f⟩ := left h.1
      obtain ⟨_,x⟩ := right h.2
      exact ⟨_,.app f x⟩
    | bind _ _ _ _ left right =>
      intro h
      obtain ⟨_,a⟩ := left h.1
      obtain ⟨_,b⟩ := right h.2
      exact ⟨_,.bind a b⟩
  · rintro ⟨_,code⟩
    induction code with
    | ident hit =>
      cases hit with
      | bound localHit => exact .inl (List.mem_of_getElem? localHit.get)
      | global _ globalHit => exact .inr (List.mem_of_getElem? globalHit.get)
    | sort => trivial
    | reflect ok => exact Option.isSome_iff_exists.mpr ⟨_,ok⟩
    | paren _ ih => exact ih
    | app _ _ left right | bind _ _ left right => exact ⟨left,right⟩

theorem Parsed.available (p : Parsed m expand text f) (hit : f.rows[i]? = some row) :
    Available expand (f.names.take i) [] row.target ∧
    Available expand (f.names.take i) [] row.witness := by
  obtain ⟨_,_,_,_,_,_,_,_,_,decl⟩ := p.slot hit
  cases decl with
  | mk a b => exact ⟨available_iff.mpr ⟨_,a⟩,available_iff.mpr ⟨_,b⟩⟩

theorem Parsed.read (p : Parsed m expand text f) (hit : (text.splitOn 10)[i]? = some line) :
    readLine line = f.rows[i]? := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [← p.batch.size] at lt
  obtain ⟨_,_,_,_,found,parsed,_⟩ := p.slot (List.getElem?_eq_getElem lt)
  rw [hit] at found
  cases found
  exact (readLine_iff.mpr parsed).trans (List.getElem?_eq_getElem lt).symm

theorem parse_text_limit (over : textLimit m < text.length) : parse m expand text = none :=
  parse_none_iff.mpr fun ⟨_,p⟩ => Nat.not_le.mpr over p.span.2.1

theorem parse_declaration_limit (over : 16384 < (text.splitOn 10).length) :
    parse m expand text = none := by
  apply parse_none_iff.mpr
  rintro ⟨_,p⟩
  rw [← p.declared.1] at over
  exact Nat.not_le.mpr over p.declarations

theorem parse_bad_line (hit : (text.splitOn 10)[i]? = some line) (bad : readLine line = none) :
    parse m expand text = none := by
  apply parse_none_iff.mpr
  rintro ⟨f,p⟩
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [← p.batch.size] at lt
  rw [p.read hit,List.getElem?_eq_getElem lt] at bad
  contradiction

theorem parse_duplicate {other : Bytes} {second : Row} (diff : i ≠ j)
    (left : (text.splitOn 10)[i]? = some line) (right : (text.splitOn 10)[j]? = some other)
    (a : readLine line = some row) (b : readLine other = some second) (eq : row.name = second.name) :
    parse m expand text = none := by
  apply parse_none_iff.mpr
  rintro ⟨f,p⟩
  rw [p.read left] at a
  rw [p.read right] at b
  apply diff
  apply p.nodup.eq_of_getElem?_eq
  · rw [Frame.names,List.length_map]
    exact (List.getElem?_eq_some_iff.mp a).choose
  · simp [Frame.names, a, b, eq]

/-! ## The first rejected declaration -/

variable {fuel n : Nat} {s t : State}

private theorem noChange {ks : List Kind} (p : Progress s t ks) (empty : ks = []) :
    t.globals = s.globals := by
  obtain ⟨more,eq,kinds⟩ := p.extension
  rw [List.map_eq_nil_iff.mp (kinds.trans empty),List.append_nil] at eq
  exact eq

private theorem error_without_commit (v : s.Valid) (empty : commits ws = [])
    (err : run fuel s ws = .error n) : n = s.globals.length + 1 := by
  induction s, ws using run.induct fuel with
  | case1 => contradiction
  | case2 => cases err; rfl
  | case3 _ _ _ _ failed => rw [run,failed] at err; cases err; rfl
  | case4 _ _ _ _ _ ok ih =>
    rw [run,ok] at err
    rw [commits,List.append_eq_nil_iff] at empty
    have p := step_sound v ok
    rw [ih p.valid empty.2 err, noChange p empty.1]

private theorem Declares.last (h : Declares expand g row ws) (q : ExpansionOK expand) :
    ∃ pre, ws = pre ++ [row.kind.opcode,0] ∧ pre.length % 2 = 0 ∧ TermKernel.commits pre = [] := by
  cases h with
  | mk a b =>
    have := a.aligned q
    have := b.aligned q
    refine ⟨_,rfl,by rw [List.length_append]; omega,?_⟩
    rw [a.commits q]
    simpa [TermKernel.commits] using b.commits q []

private theorem Declares.failed (h : Declares expand g row ws) (q : ExpansionOK expand)
    (v : s.Valid) (err : run fuel s ws = .error n) : n = s.globals.length + 1 := by
  obtain ⟨_,rfl,even,empty⟩ := h.last q
  rw [run_append _ _ _ even] at err
  split at err
  · rename_i mid past
    rw [run] at err
    split at err <;> try contradiction
    cases err
    rw [noChange (run_sound v past) empty]
  · cases err
    exact error_without_commit v empty ‹_›

private theorem Declares.completed (h : Declares expand g row ws) (q : ExpansionOK expand)
    (v : s.Valid) (ok : run fuel s ws = .ok t) :
    t.globals.length = s.globals.length + 1 ∧ finish t = .ok t.globals := by
  obtain ⟨_,rfl,even,empty⟩ := h.last q
  obtain ⟨_,past,last⟩ := run_split even ok
  rw [run] at last
  split at last <;> try contradiction
  cases last
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := commit_iff.mp ‹_›
  simp [finish,noChange (run_sound v past) empty]

private theorem Batch.completed {ls rs} (h : Batch expand g ls rs ws) (q : ExpansionOK expand)
    (v : s.Valid) (nonempty : 0 < rs.length) (ok : run fuel s ws = .ok t) :
    finish t = .ok t.globals := by
  induction h generalizing s with
  | nil => contradiction
  | @cons _ _ _ _ rows _ _ _ _ code tail ih =>
    obtain ⟨_,past,rest⟩ := run_split (code.aligned q) ok
    cases rows with
    | nil => cases tail; cases rest; exact (code.completed q v past).2
    | cons => exact ih (run_sound v past).valid (Nat.succ_pos _) rest

private theorem Batch.failed {ls rs} (h : Batch expand g ls rs ws) (q : ExpansionOK expand)
    (v : s.Valid) (err : run fuel s ws = .error n) :
    ∃ i row pre own post mid, n = s.globals.length + i + 1 ∧ rs[i]? = some row ∧
      ws = pre ++ own ++ post ∧ Batch expand g (ls.take i) (rs.take i) pre ∧
      Declares expand (g ++ (rs.take i).map Row.name) row own ∧
      run fuel s pre = .ok mid ∧ run fuel mid own = .error n := by
  induction h generalizing s with
  | nil => contradiction
  | @cons _ _ _ row _ code tail line fresh decl _ ih =>
    rw [run_append _ _ _ (decl.aligned q)] at err
    split at err
    · rename_i mid past
      have size := (decl.completed q v past).1
      obtain ⟨i,r,pre,own,post,next,atIndex,hit,rfl,prior,bad,done,failure⟩ :=
        ih (run_sound v past).valid err
      refine ⟨i+1,r,code ++ pre,own,post,next,by omega,hit,by simp,
        .cons line fresh decl prior,by simpa using bad,?_,failure⟩
      rw [run_append _ _ _ (decl.aligned q),past]
      exact done
    · rename_i _ failure
      cases err
      exact ⟨0,row,[],code,tail,s,decl.failed q v failure,rfl,rfl,.nil,by simpa,rfl,failure⟩

/-- The verifier's one-based error index is exactly the first row whose
own actions fail, starting after all successful earlier rows. The tail
cannot repair this failure. No semantic assumptions on quotes are needed. -/
theorem Parsed.reject_iff (p : Parsed m expand text f) (q : ExpansionOK expand) :
    verifyWith m f.words = .error n ↔
      ∃ i row pre own post mid, n = i + 1 ∧ f.rows[i]? = some row ∧
        f.words.tail = pre ++ own ++ post ∧
        Batch expand [] ((text.splitOn 10).take i) (f.rows.take i) pre ∧
        Declares expand (f.names.take i) row own ∧
        run m.depth TermKernel.initial pre = .ok mid ∧ run m.depth mid own = .error n := by
  obtain ⟨count,eq,cap,len⟩ := p.extent
  have exactError : verifyWith m f.words = .error n ↔ run m.depth TermKernel.initial f.words.tail = .error n := by
    conv => lhs; rw [eq,verifyWith,ite_eq_left ⟨cap,len⟩]
    cases ran : run m.depth TermKernel.initial f.words.tail with
    | error => simp
    | ok t => simp [p.batch.completed q initial_valid p.declared.2 ran]
  rw [exactError]
  constructor
  · intro err
    simpa [TermKernel.initial, Frame.names] using p.batch.failed q initial_valid err
  · rintro ⟨_,_,_,_,_,_,_,_,parts,prior,decl,past,failure⟩
    rw [parts,List.append_assoc,run_append _ _ _ (prior.aligned q),past]
    dsimp only
    rw [run_append _ _ _ (decl.aligned q),failure]

end FormLang.Stage2.TermSource
