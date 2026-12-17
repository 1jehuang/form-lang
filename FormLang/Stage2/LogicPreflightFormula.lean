import FormLang.Stage2.LogicSource
import FormLang.Stage2.ProofPlan

/-!
# Undo one generated implication

The bytes inside the generated parentheses are the *original* goal of
an earlier logical declaration. Its complete parse is essential: arbitrary
bytes could contain an unmatched `)` and change where the prefix ends.
The earlier parser and the expanded parser need not have the same fuel.
-/
namespace FormLang.Stage2.LogicSource
open LogicLedger

variable {g goal : Bytes} {ts rest : Tokens} {s : Scope} {p : Prec} {x : Term s} {n : Nat}

theorem Lex.firstToken {c cs t more} (lexed : Lex (c :: cs) ts)
    (ns : LogicSource.space c = false) (first : nextToken c cs = some (t,more)) :
    ∃ tail, ts = t :: tail ∧ Lex more tail := by
  cases lexed with
  | space sp => cases ns.symm.trans sp
  | token _ part tail => cases first.symm.trans (nextToken_iff.mpr part); exact ⟨_,rfl,tail⟩

private theorem Lex.skip {c cs} (lexed : Lex (c :: cs) ts) (sp : LogicSource.space c = true) : Lex cs ts := by
  cases lexed with
  | space _ tail => exact tail
  | token ns => cases ns.symm.trans sp

private theorem Piece.before_right {c cs t more} (part : Piece c cs t more)
    (no : ∀ k, t ≠ .number k) (tail : Bytes) :
    Piece c (cs ++ 41 :: tail) t (more ++ 41 :: tail) := by
  cases part with
  | name start run =>
    rw [List.append_assoc]
    refine .name start ⟨run.all,?_⟩
    cases more with
    | nil => intro c cs eq; cases eq; rfl
    | cons d ds => intro c cs eq; cases eq; exact run.stop d ds rfl
  | number => exact absurd rfl (no _)
  | arrow => exact .arrow
  | mark mark => exact .mark mark

private theorem Lex.before_right {tail : Bytes} {full : Tokens} (left : Lex g ts)
    (no : ∀ k, Token.number k ∉ ts) (all : Lex (g ++ 41 :: tail) full) :
    ∃ more, full = ts ++ more ∧ Lex (41 :: tail) more := by
  induction left generalizing full with
  | nil => exact ⟨_,rfl,all⟩
  | space sp _ ih => exact ih no (all.skip sp)
  | token ns part _ ih =>
    have step := part.before_right (fun k eq => no k (by rw [eq]; exact .head _)) tail
    obtain ⟨_,rfl,right⟩ := all.firstToken ns (nextToken_iff.mpr step)
    obtain ⟨more,rfl,lexed⟩ := ih (fun k mem => no k (.tail _ mem)) right
    exact ⟨more,rfl,lexed⟩

private theorem Names.no_number {ws k} (h : Names ts ws rest)
    (no : Token.number k ∉ rest) : Token.number k ∉ ts := by
  induction h with
  | last => simpa using no
  | more _ ih => simpa using ih no

private theorem Formula.no_number {k} (h : Formula n s p ts x rest)
    (no : Token.number k ∉ rest) : Token.number k ∉ ts := by
  induction h with
  | atom | pred => simpa using no
  | holds path =>
    cases path with
    | empty => simpa using no
    | names names => simpa using names.no_number no
  | parens _ ih => simpa using ih (by simpa using no)
  | all _ ih => simpa using ih no
  | single _ _ ih | stop _ _ ih => exact ih no
  | conj _ _ left right | imp _ _ left right => exact left (by simpa using right no)

private theorem Lex.premise {full : Tokens} {x : Statement} (lexed : Lex g ts)
    (claim : Formula 129 .outer .loose ts x [])
    (all : Lex (ProofSource.premise g ++ goal) full) :
    ∃ more, Lex goal more ∧ full = .left :: (ts ++ .right :: .arrow :: more) := by
  simp only [ProofSource.premise,List.cons_append,List.append_assoc,List.nil_append] at all
  obtain ⟨_,rfl,inside⟩ := all.firstToken rfl (t := .left) (by rfl)
  obtain ⟨_,rfl,after⟩ := lexed.before_right (fun _ => claim.no_number List.not_mem_nil) inside
  obtain ⟨_,rfl,arrow⟩ := after.firstToken rfl (t := .right) (by rfl)
  obtain ⟨_,rfl,more⟩ := (arrow.skip rfl).firstToken rfl (t := .arrow) (by rfl)
  exact ⟨_,more.skip rfl,rfl⟩

private theorem Names.extend {ws} (h : Names ts ws rest) (tail : Tokens) :
    Names (ts ++ tail) ws (rest ++ tail) := by
  induction h with
  | last => exact .last
  | more _ ih => exact .more ih

private theorem not_head {t : Token} (no : rest.head? ≠ some t) (ne : Token.right ≠ t)
    (tail : Tokens) : (rest ++ .right :: tail).head? ≠ some t := by
  cases rest with
  | nil => exact fun eq => ne (Option.some.inj eq)
  | cons => exact no

private theorem Formula.extend (h : Formula n s p ts x rest) (tail : Tokens) :
    Formula n s p (ts ++ .right :: tail) x (rest ++ .right :: tail) := by
  induction h with
  | atom nf no => exact .atom nf (not_head no (by decide) _)
  | pred nf nh => exact .pred nf nh
  | holds path =>
    cases path with
    | empty => exact .holds .empty
    | names names => exact .holds (.names (names.extend _))
  | parens _ ih => exact .parens ih
  | all _ ih => exact .all ih
  | single _ no ih => exact .single ih (not_head no (by decide) _)
  | conj _ _ left right => exact .conj left right
  | stop _ no ih => exact .stop ih (not_head no (by decide) _)
  | imp _ _ left right => exact .imp left right

private theorem Formula.raise (h : Formula n s p ts x rest) : Formula (n+1) s p ts x rest := by
  induction h with
  | atom nf no => exact .atom nf no
  | pred nf nh => exact .pred nf nh
  | holds path => exact .holds path
  | parens _ ih => exact .parens ih
  | all _ ih => exact .all ih
  | single _ no ih => exact .single ih no
  | conj _ _ left right => exact .conj left right
  | stop _ no ih => exact .stop ih no
  | imp _ _ left right => exact .imp left right

private theorem Names.unique {ws ws' rest'} (a : Names ts ws rest) (b : Names ts ws' rest') :
    ws = ws' ∧ rest = rest' := by
  induction a generalizing ws' rest' with
  | last => cases b; exact ⟨rfl,rfl⟩
  | more _ ih =>
    cases b with
    | more next => obtain ⟨rfl,rfl⟩ := ih next; exact ⟨rfl,rfl⟩

private theorem Path.unique {ws ws' rest'} (a : Path ts ws rest) (b : Path ts ws' rest') :
    ws = ws' ∧ rest = rest' := by
  cases a with
  | empty => cases b with | empty => exact ⟨rfl,rfl⟩ | names names => cases names
  | names names =>
    cases b with
    | empty => cases names
    | names other => exact names.unique other

private theorem Formula.unique {m y rest'} (a : Formula n s p ts x rest)
    (b : Formula m s p ts y rest') : x = y ∧ rest = rest' := by
  induction a generalizing m rest' with
  | atom nf no => cases b <;> first | exact ⟨rfl,rfl⟩ | exact absurd rfl no | exact absurd rfl nf
  | pred nf nh =>
    cases b with
    | atom _ no => exact absurd rfl no
    | pred => exact ⟨rfl,rfl⟩
    | holds => exact absurd rfl nh
  | holds path =>
    cases b with
    | atom _ no => exact absurd rfl no
    | pred _ nh => exact absurd rfl nh
    | holds other => obtain ⟨rfl,rfl⟩ := path.unique other; exact ⟨rfl,rfl⟩
  | parens _ ih =>
    cases b with
    | parens inner => obtain ⟨rfl,eq⟩ := ih inner; exact ⟨rfl,(List.cons.inj eq).2⟩
  | all _ ih =>
    cases b with
    | atom nf => exact absurd rfl nf
    | all body => obtain ⟨rfl,rfl⟩ := ih body; exact ⟨rfl,rfl⟩
  | single _ no ih =>
    cases b with
    | single h _ => exact ih h
    | conj h _ => exact False.elim (no (by rw [(ih h).2]; rfl))
  | conj _ _ left right =>
    cases b with
    | single h no => exact False.elim (no (by rw [← (left h).2]; rfl))
    | conj h k =>
      obtain ⟨rfl,eq⟩ := left h
      cases eq
      obtain ⟨rfl,rfl⟩ := right k
      exact ⟨rfl,rfl⟩
  | stop _ no ih =>
    cases b with
    | stop h _ => exact ih h
    | imp h _ => exact False.elim (no (by rw [(ih h).2]; rfl))
  | imp _ _ left right =>
    cases b with
    | stop h no => exact False.elim (no (by rw [← (left h).2]; rfl))
    | imp h k =>
      obtain ⟨rfl,eq⟩ := left h
      cases eq
      obtain ⟨rfl,rfl⟩ := right k
      exact ⟨rfl,rfl⟩

/-- The full formula parse needed from each previously reached job. -/
def Claim (g : Bytes) (x : Statement) : Prop := ∃ ts, Lex g ts ∧ Formula 129 .outer .loose ts x []

/-- Removing a generated premise recovers the exact right operand, including
its top-level binder scope. The lost depth is restored only on this suffix. -/
theorem Claim.unprefix {a z : Statement} (earlier : Claim g a)
    (expanded : Claim (ProofSource.premise g ++ goal) z) :
    ∃ b, Claim goal b ∧ z = .imp a b := by
  obtain ⟨ts,lexed,claim⟩ := earlier
  obtain ⟨_,all,full⟩ := expanded
  obtain ⟨tail,right,rfl⟩ := lexed.premise claim all
  have lhs : Formula 130 .outer .tight (.left :: (ts ++ .right :: .arrow :: tail)) a
      (.arrow :: tail) := .single (.parens (claim.extend _)) (by simp)
  cases full with
  | stop h _ => cases (lhs.unique h).2
  | imp h k =>
    obtain ⟨rfl,eq⟩ := lhs.unique h
    cases eq
    exact ⟨_,⟨_,right,k.raise⟩,rfl⟩

end FormLang.Stage2.LogicSource
