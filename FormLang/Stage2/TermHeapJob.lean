import FormLang.Stage2.TermHeapGraph

/-!
# From a heap request to a kernel operation

`Request` decodes only the *inputs*. `Answer` is a postcondition proved by
induction on a returning call in `TermHeapRewrite`. In particular, it has to
provide a successful kernel depth, not just preserve equality if both sides
happen to succeed. A guest budget is not a kernel depth.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermKernel

inductive Op where
  | shift (t : Term) (n cut : Nat)
  | subst (t x : Term) (cut : Nat)
  | make (t : Term)
  | app (f x : Term)

/-- Before restoring normal form. -/
def Op.raw : Op → Term
  | .shift t n c => t.shift n c
  | .subst t x c => t.subst x c
  | .make t => t
  | .app f x => .app f x

/-- The existing checker functions, with no separate evaluator. -/
def Op.eval (depth : Nat) : Op → Option Term
  | .shift t n c => some (t.shift n c)
  | .subst t x c => Term.rewrite depth x c t
  | .make t => some t
  | .app f x => Term.applyNF depth f x

/-- Both operands of `intern` are normal before checking for a lambda
head. In substitution mode `lift` need not be zero or relevant. -/
inductive Request (s : World) : Job → Op → Prop where
  | shift {p n c t} : Stored s p t →
      Request s (.rewrite ⟨p,0,c,n⟩) (.shift t n c)
  | subst {p q n c t x} : Stored s p t → Stored s q x →
      Request s (.rewrite ⟨p,q,c,n⟩) (.subst t x c)
  | sort {u} : Request s (.intern ⟨0,u,0⟩) (.make (.sort u))
  | var {i} : Request s (.intern ⟨1,i,0⟩) (.make (.var i))
  | pi {p q a b} : Stored s p a → Stored s q b →
      Request s (.intern ⟨2,p,q⟩) (.make (.pi a b))
  | lam {p q a b} : Stored s p a → Stored s q b →
      Request s (.intern ⟨3,p,q⟩) (.make (.lam a b))
  | app {p q f x} : Stored s p f → Stored s q x →
      Request s (.intern ⟨4,p,q⟩) (.app f x)

/-- `Job.valid` only protects addresses used by dispatch. These additional
checks give enough information to decode the requested *triple*, including
the two child pointers not necessarily dereferenced by dispatch itself. -/
def Admissible (n : Nat) : Job → Prop
  | .rewrite key => key.Valid n
  | .intern tr => tr.tag ≤ 4 ∧
      if tr.tag < 2 then tr.b = 0 ∧ tr.a < 2^64 ∧ (tr.tag = 1 → 0 < tr.a)
      else Ptr n tr.a ∧ Ptr n tr.b

variable {s u : World} {j : Job} {op : Op} {p r d k : Nat} {t y : Term}

theorem Heap.request (heap : Heap s) (ok : Admissible s.len j) : ∃ op, Request s j op := by
  cases j with
  | rewrite key =>
    obtain ⟨p,q,c,n⟩ := key
    obtain ⟨node,sub,_,_⟩ := (show Key.Valid ⟨p,q,c,n⟩ s.len from ok)
    obtain ⟨t,h⟩ := heap.stored node
    rcases sub with zero|ptr
    · change q = 0 at zero
      subst q; exact ⟨_, .shift h⟩
    · obtain ⟨x,a⟩ := heap.stored ptr
      exact ⟨_, .subst h a⟩
  | intern tr =>
    obtain ⟨tag,a,b⟩ := tr
    simp only [Admissible] at ok
    obtain ⟨bound, operands⟩ := ok
    split at operands
    · obtain ⟨rfl,_,_⟩ := operands
      rcases (show tag = 0 ∨ tag = 1 by omega) with rfl|rfl
      · exact ⟨_, .sort⟩
      · exact ⟨_, .var⟩
    · obtain ⟨x,l⟩ := heap.stored operands.1
      obtain ⟨y,r⟩ := heap.stored operands.2
      rcases (show tag = 2 ∨ tag = 3 ∨ tag = 4 by omega) with rfl|rfl|rfl
      · exact ⟨_, .pi l r⟩
      · exact ⟨_, .lam l r⟩
      · exact ⟨_, .app l r⟩

theorem Request.old (req : Request s j op) (grow : Old s u) : Request u j op := by
  cases req with
  | sort => exact .sort
  | var => exact .var
  | shift h => exact .shift (h.old grow)
  | subst h a => exact .subst (h.old grow) (a.old grow)
  | pi l r => exact .pi (l.old grow) (r.old grow)
  | lam l r => exact .lam (l.old grow) (r.old grow)
  | app l r => exact .app (l.old grow) (r.old grow)

theorem Op.mono (le : k ≤ d) (ok : op.eval k = some y) : op.eval d = some y := by
  cases op with
  | shift | make => exact ok
  | subst => exact Term.rewrite_mono le ok
  | app => exact Term.applyNF_mono le ok

theorem Op.unique (left : op.eval k = some t) (right : op.eval d = some y) : t = y := by
  rcases Nat.le_total k d with le|le
  · exact Option.some.inj ((Op.mono le left).symm.trans right)
  · exact Option.some.inj (left.symm.trans (Op.mono le right))

theorem Request.red (req : Request s j op) (ok : op.eval d = some y) : Red op.raw y := by
  cases req with
  | subst h a => exact (Term.rewrite_sound h.normal a.normal ok).1
  | app f x => exact (Term.applyNF_sound f.normal x.normal ok).1
  | shift | sort | var | pi | lam => cases ok; exact .refl

/-- A witness for the checker budget and the exact normal value at `r`. -/
def Answer (s : World) (r : Nat) (op : Op) :=
  ∃ y d, Stored s r y ∧ op.eval d = some y

def Computes (s : World) (j : Job) (r : Nat) :=
  ∀ ⦃op⦄, Request s j op → Answer s r op

theorem Answer.make_iff : Answer s r (.make t) ↔ Stored s r t := by
  constructor
  · rintro ⟨_,_,h,eq⟩; cases eq; exact h
  · exact fun h => ⟨_,0,h,rfl⟩

theorem Answer.shift_iff {n c} : Answer s r (.shift t n c) ↔ Stored s r (t.shift n c) :=
  make_iff

/-- Uniform conclusion for every kind of job. A small budget can still fail,
but even a smaller *successful* budget must return the same syntax. -/
structure Refines (s : World) (r : Nat) (op : Op) (y : Term) : Prop extends Stored s r y where
  free : s.mem (r+5) = y.free
  reduction : Red op.raw y
  eventually : ∃ k, ∀ d, k ≤ d → op.eval d = some y
  agrees : ∀ ⦃d z⦄, op.eval d = some z → z = y

theorem Answer.refines (ans : Answer s r op) (req : Request u j op) (cache : Cached s) :
    ∃ y, Refines s r op y := by
  obtain ⟨y,k,h,ok⟩ := ans
  exact ⟨y,h,h.rep.free cache,req.red ok,⟨k,fun _ le => Op.mono le ok⟩,
    fun _ _ eq => Op.unique eq ok⟩

end FormLang.Stage2.TermHeap
