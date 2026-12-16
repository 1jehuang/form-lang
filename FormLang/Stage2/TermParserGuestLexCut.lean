import FormLang.Stage2.TermParserGuestEntry

/-!
# The LF-delimited cut of the flat slot 10 token stream

A `Piece` is read against the *entire* remaining job. Neither identifier
characters nor a second byte of a two-byte mark can consume LF. Thus the
first line of the suffix is exactly the suffix of that line, even for
trailing whitespace or an empty line.
-/
namespace FormLang.Stage2.TermParserGuest.Lex
open TermSource hiding Run

variable {c v : Nat} {cs rest line w ws : Bytes} {ls : List Bytes} {t : Tag}

private theorem split_cons (ne : c ≠ 10) (eq : rest.splitOn 10 = line :: ls) :
    (c :: rest).splitOn 10 = (c :: line) :: ls := by
  rw [List.splitOn_cons_eq_ite_modifyHead,ite_eq_right (by simpa using ne),eq]; rfl

private theorem head_of_cut (eq : rest.splitOn 10 = (v :: line) :: ls) : rest.head? = some v := by
  have same := congrArg (fun xs => [10].intercalate xs) eq
  rw [List.intercalate_splitOn] at same
  rw [same]
  cases ls with
  | nil => rfl
  | cons => rw [List.intercalate_cons_of_ne_nil (by simp)]; rfl

private theorem split_word (h : TermSource.Run w rest) (eq : rest.splitOn 10 = line :: ls) :
    (w ++ rest).splitOn 10 = (w ++ line) :: ls ∧ TermSource.Run w line := by
  have noLF : 10 ∉ w := fun hit => by have := h.all 10 hit; contradiction
  refine ⟨?_,h.all,?_⟩
  · clear h
    induction w with
    | nil => exact eq
    | cons d ds ih =>
      simp only [List.mem_cons,not_or] at noLF
      exact split_cons (Ne.symm noLF.1) (ih noLF.2)
  · cases line with
    | nil => trivial
    | cons d ds =>
      have head := head_of_cut eq
      have stop := h.boundary
      rw [head] at stop
      exact stop

private theorem head_ne (eq : rest.splitOn 10 = line :: ls) (ne : rest.head? ≠ some v) :
    line.head? ≠ some v := by
  intro e
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp e
  exact ne (head_of_cut eq)

private theorem split_mark (mark : punctuation c cs = some (t,rest))
    (eq : rest.splitOn 10 = line :: ls) :
    ∃ tail, cs.splitOn 10 = tail :: ls ∧ punctuation c tail = some (t,line) := by
  unfold punctuation at mark
  split at mark
  · subst c; cases mark; exact ⟨_,eq,rfl⟩
  split at mark
  · subst c; cases mark; exact ⟨_,eq,rfl⟩
  split at mark
  · subst c; cases mark; exact ⟨_,eq,rfl⟩
  split at mark
  · subst c
    split at mark
    · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp ‹cs.head? = some 61›
      cases mark
      exact ⟨61 :: line,split_cons (by decide) eq,rfl⟩
    · cases mark
      exact ⟨_,eq,by simp [punctuation,head_ne eq (show cs.head? ≠ some 61 by assumption)]⟩
  split at mark
  · rename_i hit
    obtain ⟨rfl,e⟩ := hit
    obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp e
    cases mark
    exact ⟨62 :: line,split_cons (by decide) eq,rfl⟩
  split at mark
  · rename_i hit
    obtain ⟨rfl,e⟩ := hit
    obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp e
    cases mark
    exact ⟨62 :: line,split_cons (by decide) eq,rfl⟩
  contradiction

private theorem split_piece (h : Piece c cs t rest) (ne : c ≠ 10) (eq : rest.splitOn 10 = line :: ls) :
    ∃ tail, (c :: cs).splitOn 10 = (c :: tail) :: ls ∧ Piece c tail t line := by
  cases h with
  | word start letters found =>
    obtain ⟨cut,run⟩ := split_word letters eq
    exact ⟨_,split_cons ne cut,.word start run found⟩
  | quote letters found =>
    obtain ⟨cut,run⟩ := split_word letters eq
    exact ⟨_,split_cons ne cut,.quote run found⟩
  | mark plain notAt mark =>
    obtain ⟨tail,cut,hit⟩ := split_mark mark eq
    exact ⟨_,split_cons ne cut,.mark plain notAt hit⟩

/-- A job cursor may start after whitespace in its first line. Every
subsequent line starts with spacing reset, as in the standalone lexer. -/
def Cut (a : Table) (q : Nat → Prop) (gap : Bool) (xs data : Bytes) :=
  ∃ line ls ts front, ∃ (e : Bool) (tail : Bytes),
    xs.splitOn 10 = line :: ls ∧ Tokens gap line ts ∧ Wire a ts front ∧
    (∀ i b, ⟨.reflect i,b⟩ ∈ ts → q i) ∧ Lexed a q ls tail ∧
    data = front ++ [if ls.isEmpty then 0 else 10,0,e.toNat] ++ tail

variable {a b : Table} {q : Nat → Prop} {gap : Bool}

theorem Cut.lexed (h : Cut a q false cs ws) : Lexed a q (cs.splitOn 10) ws := by
  obtain ⟨_,_,_,_,_,_,eq,tokens,wire,quoted,tail,rfl⟩ := h
  rw [eq]; exact .cons tokens wire quoted tail

theorem Cut.done : Cut a q gap [] [0,0,gap.toNat] :=
  ⟨[],[],[],[],gap,[],rfl,.done,.nil,(fun _ _ h => by cases h),.nil,rfl⟩

theorem Cut.skip (blank : space c = true) (h : Cut a q true cs ws) :
    Cut a q gap (c :: cs) ws := by
  have ne : c ≠ 10 := fun e => by subst c; contradiction
  obtain ⟨_,_,_,_,e,_,eq,tokens,wire,quoted,tail,rfl⟩ := h
  exact ⟨_,_,_,_,e,_,split_cons ne eq,.skip blank tokens,wire,quoted,tail,rfl⟩

theorem Cut.lf (h : Cut a q false cs ws) : Cut a q gap (10 :: cs) (10 :: 0 :: gap.toNat :: ws) := by
  refine ⟨[],cs.splitOn 10,[],[],gap,ws,?_,.done,.nil,(fun _ _ h => by cases h),h.lexed,?_⟩
  · rw [List.splitOn_cons_eq_ite_modifyHead,ite_eq_left (by decide)]
  · simp [List.splitOn_ne_nil]

theorem Cut.emit (ne : c ≠ 10) (ch : space c = false) (piece : Piece c cs t rest)
    (arg : Arg a t v) (req : ∀ i, t = .reflect i → q i) (h : Cut a q false rest ws) :
    Cut a q gap (c :: cs) (tagCode t :: v :: gap.toNat :: ws) := by
  obtain ⟨_,_,_,_,e,_,eq,tokens,wire,quoted,tail,rfl⟩ := h
  obtain ⟨_,cut,localPiece⟩ := split_piece piece ne eq
  refine ⟨_,_,_,_,e,_,cut,.emit ch localPiece tokens,.cons arg wire,?_,tail,rfl⟩
  intro i b hit
  rcases List.mem_cons.mp hit with first | later
  · cases first; exact req _ rfl
  · exact quoted _ _ later

theorem arg_extend (ext : Extends a b) (arg : Arg a t v) : Arg b t v := by
  cases t with
  | ident n => exact ⟨(ext arg.1).1,arg.2.trans (ext arg.1).2.symm⟩
  | _ => exact arg

theorem code_ne (t : Tag) : tagCode t ≠ 0 := by
  cases t with
  | decl k => cases k <;> decide
  | binder k => cases k <;> decide
  | _ => exact Nat.succ_ne_zero _

end FormLang.Stage2.TermParserGuest.Lex
