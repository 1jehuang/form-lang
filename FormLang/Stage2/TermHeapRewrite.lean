import FormLang.Stage2.TermHeapBudget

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

variable {s : World} {j : Job} {p q r c n lift d : Nat} {t x : Term}

/-- All requests at this pointer have a successful result at this *fixed*
kernel depth. No existential depth in the conclusion. -/
def AtDepth (s : World) (d : Nat) (j : Job) (r : Nat) :=
  ∀ ⦃op⦄, Request s j op → ∃ y, Stored s r y ∧ op.eval d = some y

theorem AtDepth.mono {e} (h : AtDepth s d j r) (le : d ≤ e) : AtDepth s e j r := by
  intro op req
  obtain ⟨y,a,b⟩ := h req
  exact ⟨y,a,Op.mono le b⟩

theorem AtDepth.make {tr} (h : AtDepth s d (.intern tr) r)
    (args : Request s (.intern tr) (.make t)) : Stored s r t := by
  obtain ⟨y,a,b⟩ := h args
  cases b; exact a

/-- Induction hypotheses available at a single dispatch. -/
private def Next (s : World) (d : Nat) (j : Job) (r : Nat) : Choice → Prop
  | .ret a => a = r
  | .tail j' => AtDepth s d j' r
  | .store => match j with
    | .intern tr => Row s tr r
    | _ => False
  | .memo => match j with
    | .rewrite key => ∃ a b, AtDepth s d (leftJob s.mem key) a ∧
        AtDepth s d (rightJob s.mem key) b ∧ AtDepth s d (assemble s.mem key a b) r
    | _ => False

private theorem children {key : Key} (visit : ¬s.mem (key.node+5) ≤ key.cut)
    (pair : s.mem key.node ≠ 1)
    (go : Next s d (.rewrite key) r (route s.mem lift (.rewrite key))) :
    ∃ a b, AtDepth s d (leftJob s.mem key) a ∧ AtDepth s d (rightJob s.mem key) b ∧
      AtDepth s d (assemble s.mem key a b) r := by
  rw [route, ite_eq_right visit, ite_eq_left pair] at go
  exact go

theorem AtDepth.shift (call : AtDepth s d (.rewrite ⟨p,0,c,n⟩) r)
    (h : Stored s p t) : Stored s r (t.shift n c) := by
  obtain ⟨y,a,b⟩ := call (.shift h)
  cases b; exact a

theorem AtDepth.subst (call : AtDepth s d (.rewrite ⟨p,q,c,n⟩) r)
    (h : Stored s p t) (arg : Stored s q x) :
    ∃ y, Stored s r y ∧ Term.rewrite d x c t = some y := call (.subst h arg)

theorem AtDepth.app (call : AtDepth s d (.intern ⟨4,p,q⟩) r)
    (fn : Stored s p t) (arg : Stored s q x) :
    ∃ y, Stored s r y ∧ Term.applyNF d t x = some y := call (.app fn arg)

private theorem regular (head : t.NotLam) (d x) : Term.applyNF d t x = some (.app t x) := by
  cases t <;> first | rfl | exact False.elim head

private theorem shift_head (head : t.NotLam) (n c) : (t.shift n c).NotLam := by
  cases t <;> exact head

/-- Lifting cannot expose a new beta redex, including at `right_done`. -/
private theorem shift (cache : Cached s) (body : Stored s p t)
    (go : Next s d (.rewrite ⟨p,0,c,n⟩) r (route s.mem lift (.rewrite ⟨p,0,c,n⟩))) :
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
    exact go.make .var
  | pi _ e a b | lam _ e a b =>
    obtain ⟨_,_,left,right,join⟩ := children skip (by simp [e]) go
    simp [leftJob, rightJob, rightKey, assemble, e] at left right join
    have l := left.shift ⟨a,normal.1⟩
    have h := right.shift ⟨b,normal.2⟩
    first | exact join.make (.pi l h) | exact join.make (.lam l h)
  | app _ e f x =>
    obtain ⟨_,_,left,right,join⟩ := children skip (by simp [e]) go
    simp [leftJob, rightJob, rightKey, assemble, e] at left right join
    have l := left.shift ⟨f,normal.1⟩
    have h := right.shift ⟨x,normal.2.1⟩
    obtain ⟨_,stored,ok⟩ := join.app l h
    rw [regular (shift_head normal.2.2 n c)] at ok
    cases ok; exact stored

/-- `substitute` and `insert`, including a second rewrite on the argument
at a *reset* cutoff. The old lift register cannot influence this path. -/
private theorem insert {i} (arg : Stored s q x) (row : Row s ⟨1,i,0⟩ p)
    (visit : ¬s.mem (p+5) ≤ c) (high : ¬i ≤ c)
    (go : Next s d (.rewrite ⟨p,q,c,n⟩) r (route s.mem lift (.rewrite ⟨p,q,c,n⟩))) :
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
    exact go.make .var

/-- The three subcalls are available at a common depth. Exactly one
additional level licenses the checker's original `Term.rewrite`. -/
private theorem subst (cache : Cached s) (body : Stored s p t) (arg : Stored s q x)
    (go : Next s d (.rewrite ⟨p,q,c,n⟩) r (route s.mem lift (.rewrite ⟨p,q,c,n⟩))) :
    ∃ y, Stored s r y ∧ Term.rewrite (d+1) x c t = some y := by
  by_cases skip : s.mem (p+5) ≤ c
  · simp [route, skip, Next] at go
    subst r
    rw [body.rep.free cache] at skip
    exact ⟨_,body,by simp [Term.rewrite, skip]⟩
  have high : ¬t.free ≤ c := by rwa [← body.rep.free cache]
  obtain ⟨rep, normal⟩ := body
  cases rep with
  | sort => exact False.elim (high (Nat.zero_le _))
  | var row =>
    refine ⟨_,insert arg row skip high go,?_⟩
    rw [Term.rewrite.eq_def]; exact ite_eq_right high
  | pi _ e a b | lam _ e a b =>
    obtain ⟨_,_,left,right,join⟩ := children skip (by simp [e]) go
    simp [leftJob, rightJob, rightKey, assemble, e] at left right join
    obtain ⟨u,l,el⟩ := left.subst ⟨a,normal.1⟩ arg
    obtain ⟨v,h,er⟩ := right.subst ⟨b,normal.2⟩ arg
    have built := join.make (by first | exact .pi l h | exact .lam l h)
    refine ⟨_,built,?_⟩
    rw [Term.rewrite.eq_def]
    dsimp only
    rw [ite_eq_right high]
    exact Option.bind_eq_some_iff.mpr ⟨u,el,
      Option.bind_eq_some_iff.mpr ⟨v,er,rfl⟩⟩
  | app _ e f y =>
    obtain ⟨_,_,left,right,join⟩ := children skip (by simp [e]) go
    simp [leftJob, rightJob, rightKey, assemble, e] at left right join
    obtain ⟨u,l,el⟩ := left.subst ⟨f,normal.1⟩ arg
    obtain ⟨v,h,er⟩ := right.subst ⟨y,normal.2.1⟩ arg
    obtain ⟨z,built,app⟩ := join.app l h
    refine ⟨z,built,?_⟩
    rw [Term.rewrite.eq_def]
    dsimp only
    rw [ite_eq_right high]
    exact Option.bind_eq_some_iff.mpr ⟨u,el,
      Option.bind_eq_some_iff.mpr ⟨v,er,app⟩⟩

/-- At `intern`, only tag 4 with a tag 3 left child can enter the beta
branch. Its actual body address is read at `p+2` and `lift` is unrestricted. -/
private theorem application (fn : Stored s p t) (arg : Stored s q x)
    (go : Next s d (.intern ⟨4,p,q⟩) r (route s.mem lift (.intern ⟨4,p,q⟩))) :
    ∃ y, Stored s r y ∧ Term.applyNF (d+1) t x = some y := by
  by_cases beta : s.mem p = 3
  · simp [route, beta, Next] at go
    obtain ⟨rep, normal⟩ := fn
    rw [rep.tag_eq] at beta
    cases rep with
    | lam _ _ _ b =>
      obtain ⟨y,h,eq⟩ := go.subst ⟨b,normal.2⟩ arg
      exact ⟨y,h,Term.rewrite_mono (Nat.le_succ d) eq⟩
    | sort | var | pi | app => simp [tag] at beta
  · simp [route, beta, Next] at go
    have head := fn.rep.notLam.mpr beta
    have h : Rep s r (.app t x) := .app go.ptr go.tag
      (by rw [go.a]; exact fn.rep) (by rw [go.b]; exact arg.rep)
    exact ⟨_,⟨h,fn.normal,arg.normal,head⟩,regular head (d+1) x⟩

private theorem dispatch (cache : Cached s) (go : Next s d j r (route s.mem lift j)) :
    AtDepth s (d+1) j r := by
  intro op req
  cases req with
  | shift h => exact ⟨_,shift cache h go,rfl⟩
  | subst h a => exact subst cache h a go
  | app f x => exact application f x go
  | sort => exact ⟨_,⟨.sort go,trivial⟩,rfl⟩
  | var => exact ⟨_,⟨.var go,trivial⟩,rfl⟩
  | pi l h | lam l h =>
    simp [route, Next] at go
    refine ⟨_,⟨?_,?_⟩,rfl⟩
    · constructor
      · exact go.ptr
      · exact go.tag
      · rw [go.a]; exact l.rep
      · rw [go.b]; exact h.rep
    · exact ⟨l.normal,h.normal⟩

/-- All recursive calls, including those reached by contracting a newly
exposed lambda, have finite witnesses supplied by the derivation itself. -/
theorem Budget.computes (b : Budget s d j r) (cache : Cached s) : AtDepth s d j r := by
  induction b with
  | ret _ via _ => apply dispatch cache; rw [via]; exact rfl
  | tail _ via _ ih => apply dispatch cache; rw [via]; exact ih
  | store _ via row => apply dispatch cache; rw [via]; exact row
  | pair _ via _ _ _ l h join => apply dispatch cache; rw [via]; exact ⟨_,_,l,h,join⟩
  | weaken _ le ih => exact ih.mono le

/-- Compatibility with the unmetered cache-erased relation. -/
theorem computes (path : Derives s j r) (cache : Cached s) : Computes s j r := by
  obtain ⟨d,b⟩ := Budget.exists_of_derives path
  intro op req
  obtain ⟨y,h,ok⟩ := b.computes cache req
  exact ⟨y,d,h,ok⟩

end FormLang.Stage2.TermHeap
