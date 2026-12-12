import FormLang.Sys.KInvoke

/-!
# Untimed noninterference for traces of compiled invocations

Each authorized invocation runs the compiled guest and reset code, not an
assumed pure response. The trusted host supplies a readable private arena and
stages the request, keeps the account map outside it and exposes only receipts.
The arena and scratch registers can be different at every step. Reject and
cancel decisions belong to the ingress, not guest code. A trace includes only
completed calls; totality below constructs one for every finite input list.
-/
namespace FormLang.Sys.KTrace
open Isa KService KInvoke

def admit (a : Account) (q : Request) : Bool :=
  decide (q.epoch = a.epoch ∧ a.epoch < 2^64-1 ∧ q.cancel = false ∧
    q.code.length ≤ 256 ∧ q.code.length ≤ a.fuel)

/-- Output and account are derived from the actual returned registers on success. -/
inductive Call (a : Account) (q : Request) : Response × Account → Prop where
  | denied (no : admit a q = false) : Call a q (dispatch engine a q)
  | execute {p s t u c d} (ok : admit a q) (load : Loaded q p s)
      (machine : Completed p s t u c d) :
      Call a q (receipt t,⟨a.epoch+1,a.fuel-q.code.length⟩)

theorem Call.refines {a q out} (h : Call a q out) : out = dispatch engine a q := by
  cases h with
  | denied => rfl
  | execute ok load machine =>
    obtain ⟨e,lt,c,l,f⟩ := of_decide_eq_true ok
    rw [(contract load machine).1]
    simp [dispatch,e,Nat.not_le_of_lt lt,c,Nat.not_lt_of_ge l,Nat.not_lt_of_ge f]

theorem Call.total (a : Account) (q : Request) : ∃ out, Call a q out := by
  cases e : admit a q with
  | false => exact ⟨_,.denied e⟩
  | true =>
    let s : MSt := ⟨fun i => if i = 0 then q.input.toNat else if i = 1 then 0 else q.code.length,
      loadCode q.code⟩
    have l : Loaded q 0 s := ⟨(of_decide_eq_true e).2.2.2.1,rfl,rfl,rfl,rfl,by simp [s]⟩
    obtain ⟨_,_,_,_,h⟩ := terminates l
    exact ⟨_,.execute e l h⟩

def update (s : Bank) (q : Request) (a : Account) : Bank :=
  fun i => if i = q.owner then a else s i

def report (i : Nat) (q : Request) (v : Response) (tail : List Response × Account) :=
  if i = q.owner then (v::tail.1,tail.2) else tail

inductive Trace (i : Nat) : Bank → List Request → List Response × Account → Prop where
  | nil (s) : Trace i s [] ([],s i)
  | cons {s q qs out tail} (call : Call (s q.owner) q out)
      (rest : Trace i (update s q out.2) qs tail) :
      Trace i s (q::qs) (report i q out.1 tail)

theorem Trace.refines {i s qs out} (h : Trace i s qs out) : out = observe engine i s qs := by
  induction h with
  | nil => rfl
  | cons call _ ih => rw [call.refines] at ih ⊢; rw [ih]; rfl

theorem total (i : Nat) (s : Bank) (qs : List Request) : ∃ out, Trace i s qs out := by
  induction qs generalizing s with
  | nil => exact ⟨_,.nil s⟩
  | cons q qs ih =>
    obtain ⟨out,h⟩ := Call.total (s q.owner) q
    obtain ⟨_,tr⟩ := ih (update s q out.2)
    exact ⟨_,.cons h tr⟩

theorem noninterference {i s t xs ys a b} (left : Trace i s xs a) (right : Trace i t ys b)
    (account : s i = t i)
    (visible : xs.filter (fun q => i == q.owner) = ys.filter (fun q => i == q.owner)) :
    a = b := by
  rw [left.refines,right.refines,KService.noninterference engine account visible]

end FormLang.Sys.KTrace
