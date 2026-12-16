import FormLang.Stage2.TermSource
import FormLang.Stage2.TermKernel

/-!
Relate the source *itself* to the normal target and witness at each
successful commit. `denote` neither executes actions nor normalizes. It
replaces a global with its earlier transparent value and an occurrence of a
quoted atom with the specified closed syntax. The link is directed ordinary
beta reduction, not a predicate supplied by the caller.
-/
namespace FormLang.Stage2.TermSource
open TermKernel

/-- The semantic interface of an individual reflection atom. It says nothing
about source processing or whether the atom will pass the kernel guards.
`TermSourceQuote` discharges this for the three snapshot expansions. -/
def Realizes (expand : Expand) (quoted : Nat → Term) : Prop :=
  ∀ {i ws}, expand i = some ws → ∀ {fuel s t}, run fuel s ws = .ok t →
    ∃ A, t = s.push ⟨quoted i,A⟩

/-- Read a source tree as raw syntax, resolving variables and transparent
global references in the incoming context. No typing or reduction here. -/
def denote (quoted : Nat → Term) (g : Globals) (ds : List Decl) : Scope → Expr → Option Term
  | s, .ident n =>
    match s.idxOf? (some n) with
    | some i => some (.var (i+1))
    | none => do
      let i ← g.idxOf? n
      let d ← ds[i]?
      return d.witness
  | _, .sort u => some (.sort u)
  | _, .reflect i => some (quoted i)
  | s, .paren a => denote quoted g ds s a
  | s, .app f x => do
    let fn ← denote quoted g ds s f
    let arg ← denote quoted g ds s x
    return .app fn arg
  | s, .bind k n a b => do
    let dom ← denote quoted g ds s a
    let body ← denote quoted g ds (n :: s) b
    return if k then .lam dom body else .pi dom body

structure Elaborated (quoted : Nat → Term) (g : Globals) (ds : List Decl) (r : Row) (d : Decl) : Prop where
  kind : d.kind = r.kind
  certified : Certified d
  target : ∃ a, denote quoted g ds [] r.target = some a ∧ Red a d.target
  witness : ∃ t, denote quoted g ds [] r.witness = some t ∧ Red t d.witness

variable {expand : Expand} {quoted : Nat → Term} {g : Globals} {scope : Scope} {e : Expr}
  {ws : List Nat} {fuel op arg : Nat} {s t : State}

private theorem one (ok : run fuel s [op,arg] = .ok t) : step fuel s op arg = some t := by
  rw [run] at ok
  split at ok <;> try contradiction
  cases ok
  assumption

private theorem openDomain {a A : Term} (ok : step fuel (s.push ⟨a,A⟩) 3 0 = some t) :
    ∃ u, t = ⟨s.globals, ⟨a,u,s.stack⟩ :: s.binders, []⟩ := by
  have hit := (step_iff.mp ok).2
  cases A <;> try contradiction
  by_cases room : s.binders.length < 8192 <;> simp [dispatch, State.bind, State.push, room] at hit
  exact ⟨_,hit.symm⟩

private theorem closeBody (k : Bool) {u : Nat} {a b B : Term}
    (ok : step fuel ⟨s.globals, ⟨a,u,s.stack⟩ :: s.binders, [⟨b,B⟩]⟩ (closeOp k) 0 = some t) :
    ∃ A, t = s.push ⟨if k then .lam a b else .pi a b, A⟩ := by
  have hit := (step_iff.mp ok).2
  cases k <;> cases B <;> try contradiction
  all_goals cases hit; exact ⟨_,rfl⟩

private theorem applyBody {f x A B : Term}
    (valid : ((s.push ⟨f,A⟩).push ⟨x,B⟩).Valid)
    (ok : step fuel ((s.push ⟨f,A⟩).push ⟨x,B⟩) 6 0 = some t) :
    ∃ r C, Red (.app f x) r ∧ t = s.push ⟨r,C⟩ := by
  have hit := (step_iff.mp ok).2
  cases A <;> try contradiction
  simp only [dispatch, State.apply, State.push] at hit
  split at hit <;> try contradiction
  obtain ⟨r, app, ok⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have stack := valid.stack
  exact ⟨r,_, (Term.applyNF_sound stack.2.1.normal stack.1.normal app).1, rfl⟩

/-- A successful expression run adds one operand to the *original* stack.
The proof works inside any valid ambient stack and binder context. -/
theorem Emits.meaning (h : Emits expand g scope e ws) (q : ExpansionOK expand)
    (real : Realizes expand quoted) (valid : s.Valid) (ok : run fuel s ws = .ok t) :
    ∃ raw a A, denote quoted g s.globals scope e = some raw ∧ Red raw a ∧ t = s.push ⟨a,A⟩ := by
  induction h generalizing s t with
  | ident hit =>
    cases hit with
    | bound first =>
      obtain ⟨_,_,_,_,_,eq⟩ := local_guard (one ok)
      exact ⟨_,_,_, by rw [denote, List.idxOf?_eq_some_iff.mpr first], .refl, eq⟩
    | @global i miss first =>
      obtain ⟨_,_,d,atSlot,eq⟩ := global_guard (one ok)
      change s.globals[i]? = some d at atSlot
      refine ⟨d.witness,_,_,?_,.refl,eq⟩
      simp [denote,List.idxOf?_eq_none_iff.mpr miss,List.idxOf?_eq_some_iff.mpr first,atSlot]
  | sort =>
    have hit := (step_iff.mp (one ok)).2
    rw [dispatch] at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨_,_,_,rfl,.refl,rfl⟩
  | reflect expansion =>
    obtain ⟨_,eq⟩ := real expansion ok
    exact ⟨_,_,_,rfl,.refl,eq⟩
  | paren _ ih => exact ih valid ok
  | app fn arg f x =>
    rw [List.append_assoc] at ok
    obtain ⟨_,left,rest⟩ := run_split (fn.aligned q) ok
    obtain ⟨a,_,_,rawF,redF,rfl⟩ := f valid left
    have v := (run_sound valid left).valid
    obtain ⟨_,right,last⟩ := run_split (arg.aligned q) rest
    obtain ⟨b,_,_,rawX,redX,rfl⟩ := x v right
    obtain ⟨_,_,red,eq⟩ := applyBody (run_sound v right).valid (one last)
    refine ⟨.app a b,_,_,?_,.trans (.app redF redX) red,eq⟩
    simp only [State.push] at rawX
    simp [denote,rawF,rawX]
  | @bind _ k name _ _ _ _ dom body left right =>
    simp only [List.append_assoc] at ok
    obtain ⟨_,first,rest⟩ := run_split (dom.aligned q) ok
    obtain ⟨a,_,_,rawA,redA,rfl⟩ := left valid first
    have v := (run_sound valid first).valid
    obtain ⟨_,opened,more⟩ := run_split (pre := [3,0]) rfl rest
    obtain ⟨_,rfl⟩ := openDomain (one opened)
    have vb := (run_sound v opened).valid
    obtain ⟨_,second,last⟩ := run_split (body.aligned q) more
    obtain ⟨b,_,_,rawB,redB,rfl⟩ := right vb second
    obtain ⟨_,eq⟩ := closeBody k (s := s) (one last)
    refine ⟨if k then .lam a b else .pi a b,_,_,?_,?_,eq⟩
    · dsimp only at rawB
      simp [denote,rawA,rawB]
    · cases k
      · exact .pi redA redB
      · exact .lam redA redB

/-- At the actual commit, the two operands are the reduced values of the
two source expressions in the same old environment. -/
theorem Declares.elaborated {row : Row} (h : Declares expand g row ws) (q : ExpansionOK expand)
    (real : Realizes expand quoted) (valid : s.Valid) (ok : run fuel s ws = .ok t) :
    ∃ d, Elaborated quoted g s.globals row d ∧ t = ⟨s.globals ++ [d], [], []⟩ := by
  have checked := (run_sound valid ok).valid.checked
  cases h with
  | mk target witness =>
    rw [List.append_assoc] at ok
    obtain ⟨_,first,rest⟩ := run_split (target.aligned q) ok
    obtain ⟨a,_,_,rawA,redA,rfl⟩ := target.meaning q real valid first
    obtain ⟨_,second,last⟩ := run_split (witness.aligned q) rest
    obtain ⟨w,_,_,rawW,redW,rfl⟩ := witness.meaning q real (run_sound valid first).valid second
    obtain ⟨_,_,_,_,_,_,stack,_,rfl⟩ := commit_iff.mp (one last)
    simp only [State.push, List.cons.injEq, Entry.mk.injEq] at stack
    obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,_⟩ := stack
    refine ⟨_,⟨rfl,?_,⟨a,rawA,redA⟩,⟨w,rawW,redW⟩⟩,rfl⟩
    exact checked.mem (by simp [State.push])

theorem Batch.aligned {lines rows} (h : Batch expand g lines rows ws) (q : ExpansionOK expand) :
    ws.length % 2 = 0 := by
  induction h with
  | nil => rfl
  | cons _ _ code _ ih =>
    have := code.aligned q
    rw [List.length_append]
    omega

variable {m : Mode} {text : Bytes} {f : Frame} {ds : List Decl}

/-- For every parsed row, bind its name and its *entire* raw target and
witness to the same verified table slot. All global substitutions come
from the strict prefix, including those under lambdas and anonymous Pis. -/
theorem Parsed.elaborated (p : Parsed m expand text f) (q : ExpansionOK expand)
    (real : Realizes expand quoted) (verified : verifyWith m f.words = .ok ds)
    {i : Nat} {row : Row} (hit : f.rows[i]? = some row) :
    ∃ d, ds[i]? = some d ∧ Elaborated quoted (f.names.take i) (ds.take i) row d := by
  obtain ⟨_,pre,own,post,_,_,_,splitCode,prior,code⟩ := p.slot hit
  rw [p.wire] at verified
  obtain ⟨_,_,ran,_⟩ := verifyWith_ok_iff.mp verified
  rw [splitCode,List.append_assoc] at ran
  obtain ⟨s,past,rest⟩ := run_split (prior.aligned q) ran
  obtain ⟨_,thisRow,left⟩ := run_split (code.aligned q) rest
  obtain ⟨valid,_,size⟩ := prefix_sound past
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
  rw [prior.commits q,List.length_map,List.length_take,Nat.min_eq_left (by omega)] at size
  obtain ⟨d,meaning,rfl⟩ := code.elaborated q real valid thisRow
  obtain ⟨later,eq,_⟩ := (run_sound (run_sound valid thisRow).valid left).extension
  change ds = (s.globals ++ [d]) ++ later at eq
  rw [List.append_assoc, List.singleton_append] at eq
  have cut : ds.take i = s.globals := by rw [eq, ← size, List.take_left]
  rw [cut]
  exact ⟨d,by rw [eq, ← size, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl,
    meaning⟩

end FormLang.Stage2.TermSource
