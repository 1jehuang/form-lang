import FormLang.Stage2.TermHeapJob

/-!
# Simulate every returning `rewrite` and `intern` derivation

Induction is on the cache-free call tree, *not* term size. In particular
a beta contraction may trigger a substitution larger than its caller. The
inductive hypotheses for the left, right and assembly jobs are applied to
operands decoded here, not to assumed results of either child. Non-beta
interner returns need only `TermMemo.Row` readback. `Cached` is needed since
that readback alone does not specify word 5 of newly allocated operands.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermKernel

variable {s : World} {j : Job} {p q r c n lift : Nat} {t x : Term}

/-- Induction hypotheses available at a single dispatch. -/
private def Next (s : World) (j : Job) (r : Nat) : Choice → Prop
  | .ret a => a = r
  | .tail j' => Computes s j' r
  | .store => match j with
    | .intern tr => Row s tr r
    | _ => False
  | .memo => match j with
    | .rewrite key => ∃ a b, Computes s (leftJob s.mem key) a ∧
        Computes s (rightJob s.mem key) b ∧ Computes s (assemble s.mem key a b) r
    | _ => False

private theorem children {key : Key} (visit : ¬s.mem (key.node+5) ≤ key.cut)
    (pair : s.mem key.node ≠ 1)
    (go : Next s (.rewrite key) r (route s.mem lift (.rewrite key))) :
    ∃ a b, Computes s (leftJob s.mem key) a ∧ Computes s (rightJob s.mem key) b ∧
      Computes s (assemble s.mem key a b) r := by
  rw [route, ite_eq_right visit, ite_eq_left pair] at go
  exact go

private theorem Computes.shift (call : Computes s (.rewrite ⟨p,0,c,n⟩) r)
    (h : Stored s p t) : Stored s r (t.shift n c) := Answer.shift_iff.mp (call (.shift h))

private theorem Computes.subst (call : Computes s (.rewrite ⟨p,q,c,n⟩) r)
    (h : Stored s p t) (arg : Stored s q x) :
    ∃ y d, Stored s r y ∧ Term.rewrite d x c t = some y := call (.subst h arg)

private theorem Computes.app (call : Computes s (.intern ⟨4,p,q⟩) r)
    (fn : Stored s p t) (arg : Stored s q x) :
    ∃ y d, Stored s r y ∧ Term.applyNF d t x = some y := call (.app fn arg)

private theorem regular (head : t.NotLam) (d x) : Term.applyNF d t x = some (.app t x) := by
  cases t <;> first | rfl | exact False.elim head

private theorem shift_head (head : t.NotLam) (n c) : (t.shift n c).NotLam := by
  cases t <;> exact head

/-- Lifting cannot expose a new beta redex, including at `right_done`. -/
private theorem shift (cache : Cached s) (body : Stored s p t)
    (go : Next s (.rewrite ⟨p,0,c,n⟩) r (route s.mem lift (.rewrite ⟨p,0,c,n⟩))) :
    Stored s r (t.shift n c) := by
  by_cases skip : s.mem (p+5) ≤ c
  · simp [route, skip, Next] at go
    rw [← go, (body.rep.skip cache skip n t).1]; exact body
  have high : ¬ t.free ≤ c := by rwa [← body.rep.free cache]
  obtain ⟨rep, normal⟩ := body
  cases rep with
  | sort => exact False.elim (high (Nat.zero_le _))
  | var row =>
    simp [route, skip, row.tag, row.a, Next] at go
    rw [Term.free] at high
    rw [Term.shift, ite_eq_right high]
    exact Answer.make_iff.mp (go .var)
  | pi _ e a b | lam _ e a b =>
    obtain ⟨_,_,left,right,join⟩ := children skip (by simp [e]) go
    simp [leftJob, rightJob, rightKey, assemble, e] at left right join
    have l := left.shift ⟨a,normal.1⟩
    have h := right.shift ⟨b,normal.2⟩
    first | exact Answer.make_iff.mp (join (.pi l h)) | exact Answer.make_iff.mp (join (.lam l h))
  | app _ e f x =>
    obtain ⟨_,_,left,right,join⟩ := children skip (by simp [e]) go
    simp [leftJob, rightJob, rightKey, assemble, e] at left right join
    have l := left.shift ⟨f,normal.1⟩
    have h := right.shift ⟨x,normal.2.1⟩
    obtain ⟨_,_,stored,ok⟩ := join.app l h
    rw [regular (shift_head normal.2.2 n c)] at ok
    cases ok; exact stored

/-- `substitute` and `insert`, including a second rewrite on the argument
at a *reset* cutoff. The old lift register cannot influence this path. -/
private theorem insert {i} (arg : Stored s q x) (row : Row s ⟨1,i,0⟩ p)
    (visit : ¬s.mem (p+5) ≤ c) (high : ¬i ≤ c)
    (go : Next s (.rewrite ⟨p,q,c,n⟩) r (route s.mem lift (.rewrite ⟨p,q,c,n⟩))) :
    Stored s r ((Term.var i).subst x c) := by
  have nz : q ≠ 0 := by have := arg.rep.ptr.range; omega
  simp [route, visit, row.tag, row.a, nz] at go
  rw [Term.subst, ite_eq_right high]
  split
  · rename_i hit
    by_cases zero : c = 0
    · subst c
      simp [hit, Next] at go
      rw [← go, Term.shift_zero]; exact arg
    · simp [hit, zero, Next] at go
      exact go.shift arg
  · rename_i miss
    simp [miss, Next] at go
    exact Answer.make_iff.mp (go .var)

/-- The two recursive rewrites and any new beta job may have different
witness depths. Increasing each to their maximum licenses a *single* call
of the checker's `Term.rewrite` on the original operand. -/
private theorem subst (cache : Cached s) (body : Stored s p t) (arg : Stored s q x)
    (go : Next s (.rewrite ⟨p,q,c,n⟩) r (route s.mem lift (.rewrite ⟨p,q,c,n⟩))) :
    Answer s r (.subst t x c) := by
  by_cases skip : s.mem (p+5) ≤ c
  · simp [route, skip, Next] at go
    subst r
    rw [body.rep.free cache] at skip
    exact ⟨_,1,body,by simp [Op.eval, Term.rewrite, skip]⟩
  have high : ¬t.free ≤ c := by rwa [← body.rep.free cache]
  obtain ⟨rep, normal⟩ := body
  cases rep with
  | sort => exact False.elim (high (Nat.zero_le _))
  | var row =>
    refine ⟨_,1,insert arg row skip high go,?_⟩
    rw [Op.eval, Term.rewrite.eq_def]; exact ite_eq_right high
  | pi _ e a b | lam _ e a b =>
    obtain ⟨_,_,left,right,join⟩ := children skip (by simp [e]) go
    simp [leftJob, rightJob, rightKey, assemble, e] at left right join
    obtain ⟨u,d,l,el⟩ := left.subst ⟨a,normal.1⟩ arg
    obtain ⟨v,k,h,er⟩ := right.subst ⟨b,normal.2⟩ arg
    have built := Answer.make_iff.mp (join (by first | exact .pi l h | exact .lam l h))
    refine ⟨_,max d k + 1,built,?_⟩
    rw [Op.eval, Term.rewrite.eq_def]
    dsimp only
    rw [ite_eq_right high]
    exact Option.bind_eq_some_iff.mpr ⟨u,Term.rewrite_mono (Nat.le_max_left d k) el,
      Option.bind_eq_some_iff.mpr ⟨v,Term.rewrite_mono (Nat.le_max_right d k) er,rfl⟩⟩
  | app _ e f y =>
    obtain ⟨_,_,left,right,join⟩ := children skip (by simp [e]) go
    simp [leftJob, rightJob, rightKey, assemble, e] at left right join
    obtain ⟨u,d,l,el⟩ := left.subst ⟨f,normal.1⟩ arg
    obtain ⟨v,k,h,er⟩ := right.subst ⟨y,normal.2.1⟩ arg
    obtain ⟨z,m,built,app⟩ := join.app l h
    let depth := max (max d k) m
    refine ⟨z,depth+1,built,?_⟩
    rw [Op.eval, Term.rewrite.eq_def]
    dsimp only
    rw [ite_eq_right high]
    exact Option.bind_eq_some_iff.mpr ⟨u,Term.rewrite_mono (show d ≤ depth by omega) el,
      Option.bind_eq_some_iff.mpr ⟨v,Term.rewrite_mono (show k ≤ depth by omega) er,
        Term.applyNF_mono (show m ≤ depth by omega) app⟩⟩

/-- At `intern`, only tag 4 with a tag 3 left child can enter the beta
branch. Its actual body address is read at `p+2` and `lift` is unrestricted. -/
private theorem application (fn : Stored s p t) (arg : Stored s q x)
    (go : Next s (.intern ⟨4,p,q⟩) r (route s.mem lift (.intern ⟨4,p,q⟩))) :
    Answer s r (.app t x) := by
  by_cases beta : s.mem p = 3
  · simp [route, beta, Next] at go
    obtain ⟨rep, normal⟩ := fn
    rw [rep.tag_eq] at beta
    cases rep with
    | lam _ _ _ b =>
      obtain ⟨y,d,h,eq⟩ := go.subst ⟨b,normal.2⟩ arg
      exact ⟨y,d,h,eq⟩
    | sort | var | pi | app => simp [tag] at beta
  · simp [route, beta, Next] at go
    have head := fn.rep.notLam.mpr beta
    have h : Rep s r (.app t x) := .app go.ptr go.tag
      (by rw [go.a]; exact fn.rep) (by rw [go.b]; exact arg.rep)
    exact ⟨_,0,⟨h,fn.normal,arg.normal,head⟩,regular head 0 x⟩

private theorem dispatch (cache : Cached s) (go : Next s j r (route s.mem lift j)) :
    Computes s j r := by
  intro op req
  cases req with
  | shift h => exact Answer.shift_iff.mpr (shift cache h go)
  | subst h a => exact subst cache h a go
  | app f x => exact application f x go
  | sort => exact Answer.make_iff.mpr ⟨.sort go,trivial⟩
  | var => exact Answer.make_iff.mpr ⟨.var go,trivial⟩
  | pi l h | lam l h =>
    simp [route, Next] at go
    refine Answer.make_iff.mpr ⟨?_,l.normal,h.normal⟩
    constructor
    · exact go.ptr
    · exact go.tag
    · rw [go.a]; exact l.rep
    · rw [go.b]; exact h.rep

/-- All recursive calls, including those reached by contracting a newly
exposed lambda, have finite witnesses supplied by the derivation itself. -/
theorem computes (d : Derives s j r) (cache : Cached s) : Computes s j r := by
  induction d with
  | ret _ via _ => apply dispatch cache; rw [via]; exact rfl
  | tail _ via _ ih => apply dispatch cache; rw [via]; exact ih
  | store _ via row => apply dispatch cache; rw [via]; exact row
  | pair _ via _ _ _ l h join => apply dispatch cache; rw [via]; exact ⟨_,_,l,h,join⟩

end FormLang.Stage2.TermHeap
