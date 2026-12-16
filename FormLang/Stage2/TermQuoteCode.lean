import FormLang.Stage2.TermKernel

/-!
From a term without global references to the *ordinary* ordered kernel
actions. Decoding syntax is total on these encodings, independently of
typing and resource checks. On normal terms a successful `TermKernel.run`
actually pushes that term, not just a term with the same inferred type.
-/
namespace FormLang.Stage2.TermQuote
open TermKernel

def encode : Term → List Nat
  | .sort u => [0,u]
  | .var i => [1,i]
  | .pi a b => encode a ++ [3,0] ++ encode b ++ [4,0]
  | .lam a b => encode a ++ [3,0] ++ encode b ++ [5,0]
  | .app f x => encode f ++ encode x ++ [6,0]

theorem encode_aligned (t : Term) : (encode t).length % 2 = 0 := by
  induction t <;> simp only [encode, List.length_append, List.length_cons, List.length_nil] <;> omega

theorem commits_encode (t : Term) (post : List Nat) : commits (encode t ++ post) = commits post := by
  induction t generalizing post <;>
    simp_all only [encode, List.append_assoc, List.cons_append, List.nil_append,
      commits, emitted]

/-- The structural inverse tracks binder floors. It neither infers types
nor purports to check malformed terms, indices or universe bounds. -/
private def rebuild : List Nat → List (Term × List Term) → List Term → Option Term
  | [], [], [t] => some t
  | 0 :: u :: rest, bs, stk => rebuild rest bs (.sort u :: stk)
  | 1 :: i :: rest, bs, stk => rebuild rest bs (.var i :: stk)
  | 3 :: 0 :: rest, bs, a :: stk => rebuild rest ((a,stk) :: bs) []
  | 4 :: 0 :: rest, (a,stk) :: bs, [b] => rebuild rest bs (.pi a b :: stk)
  | 5 :: 0 :: rest, (a,stk) :: bs, [b] => rebuild rest bs (.lam a b :: stk)
  | 6 :: 0 :: rest, bs, x :: f :: stk => rebuild rest bs (.app f x :: stk)
  | _, _, _ => none

def decode (words : List Nat) : Option Term := rebuild words [] []

private theorem rebuild_open (rest : List Nat) (bs : List (Term × List Term))
    (a : Term) (stk : List Term) :
    rebuild (3 :: 0 :: rest) bs (a :: stk) = rebuild rest ((a,stk) :: bs) [] := rfl

private theorem rebuild_encode (t : Term) (post : List Nat) (bs : List (Term × List Term))
    (stk : List Term) : rebuild (encode t ++ post) bs stk = rebuild post bs (t :: stk) := by
  induction t generalizing post bs stk with
  | sort | var => rfl
  | pi a b ha hb | lam a b ha hb | app a b ha hb =>
    simp only [encode, List.append_assoc, List.cons_append, List.nil_append, ha, hb, rebuild_open]
    rfl

theorem decode_encode (t : Term) : decode (encode t) = some t := by
  rw [decode, ← List.append_nil (encode t), rebuild_encode]
  rfl

theorem encode_injective {a b : Term} (eq : encode a = encode b) : a = b := by
  exact Option.some.inj ((decode_encode a).symm.trans ((congrArg decode eq).trans (decode_encode b)))

/-! The typing and fuel guards in the actual decoded machine stay in force. -/

variable {s t : State} {fuel op arg : Nat}

private theorem pair (ok : run fuel s [op,arg] = .ok t) : dispatch fuel s op arg = some t := by
  rw [run] at ok
  split at ok <;> try contradiction
  cases ok
  exact (step_iff.mp ‹_›).2

private theorem bind_shape {a ty : Term} (ok : dispatch fuel (s.push ⟨a,ty⟩) 3 0 = some t) :
    ∃ u, t = ⟨s.globals, ⟨a,u,s.stack⟩ :: s.binders, []⟩ := by
  cases ty <;> try contradiction
  by_cases room : s.binders.length < 8192 <;> simp [dispatch, State.bind, State.push, room] at ok
  exact ⟨_,ok.symm⟩

private theorem close_shape (lam : Bool) {u : Nat} {a b ty : Term}
    (ok : dispatch fuel ⟨s.globals, ⟨a,u,s.stack⟩ :: s.binders, [⟨b,ty⟩]⟩
      (if lam then 5 else 4) 0 = some t) :
    ∃ A, t = s.push ⟨if lam then .lam a b else .pi a b, A⟩ := by
  cases lam <;> cases ty <;> try contradiction
  all_goals cases ok; exact ⟨_,rfl⟩

private theorem apply_shape {f x A B : Term} (neutral : f.NotLam)
    (ok : dispatch fuel ((s.push ⟨f,A⟩).push ⟨x,B⟩) 6 0 = some t) :
    ∃ C, t = s.push ⟨.app f x,C⟩ := by
  have noBeta : Term.applyNF fuel f x = some (.app f x) := by
    cases f <;> first | rfl | contradiction
  cases A <;> try contradiction
  simp only [dispatch, State.apply, State.push] at ok
  split at ok <;> try contradiction
  obtain ⟨r,eq,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp rest
  rw [noBeta] at eq
  cases eq
  cases last
  exact ⟨_,rfl⟩

private def Pushes (fuel : Nat) (term : Term) : Prop :=
  ∀ {s t}, run fuel s (encode term) = .ok t → ∃ A, t = s.push ⟨term,A⟩

private theorem run_binder (lam : Bool) {a b : Term} (ha : Pushes fuel a) (hb : Pushes fuel b)
    (ok : run fuel s (encode a ++ [3,0] ++ encode b ++ [if lam then 5 else 4,0]) = .ok t) :
    ∃ A, t = s.push ⟨if lam then .lam a b else .pi a b, A⟩ := by
  simp only [List.append_assoc] at ok
  obtain ⟨_,left,rest⟩ := run_split (encode_aligned a) ok
  obtain ⟨_,rfl⟩ := ha left
  obtain ⟨_,opened,body⟩ := run_split (pre := [3,0]) rfl rest
  obtain ⟨_,rfl⟩ := bind_shape (pair opened)
  obtain ⟨_,right,last⟩ := run_split (encode_aligned b) body
  obtain ⟨_,rfl⟩ := hb right
  exact close_shape lam (s := s) (pair last)

/-- Arbitrary ambient globals, binders, saved operands and rewrite fuel.
Success restores *all* of them and adds exactly one operand. No hypothesis
about the type or shape of the result is required. -/
theorem run_encode {term : Term} (normal : term.Normal)
    (ok : run fuel s (encode term) = .ok t) : ∃ A, t = s.push ⟨term,A⟩ := by
  induction term generalizing s t with
  | sort u =>
    have hit := pair ok
    rw [dispatch] at hit
    split at hit <;> try contradiction
    cases hit
    exact ⟨_,rfl⟩
  | var i =>
    have hit := pair ok
    cases i with
    | zero => contradiction
    | succ i =>
      rw [dispatch] at hit
      split at hit <;> try contradiction
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      exact ⟨_,rfl⟩
  | app f x hf hx =>
    rw [encode, List.append_assoc] at ok
    obtain ⟨_,left,rest⟩ := run_split (encode_aligned f) ok
    obtain ⟨_,rfl⟩ := hf normal.1 left
    obtain ⟨_,right,last⟩ := run_split (encode_aligned x) rest
    obtain ⟨_,rfl⟩ := hx normal.2.1 right
    exact apply_shape normal.2.2 (pair last)
  | pi a b ha hb => exact run_binder false (ha normal.1) (hb normal.2) ok
  | lam a b ha hb => exact run_binder true (ha normal.1) (hb normal.2) ok

end FormLang.Stage2.TermQuote
