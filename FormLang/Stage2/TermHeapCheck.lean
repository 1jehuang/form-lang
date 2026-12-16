import FormLang.Stage2.TermHeapBind

/-!
# The two pointer comparisons and correspondence for all opcodes

In both cases we use only the sound direction of pointer equality. The
application result and its dependent type are obtained from different heap
jobs. Their correctness is derived at the same depth, even when a hit in
the second call reuses a memo entry published by the first.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact TermKernel

variable {s u : World} {σ : State} {r : Regs} {ds : List Decl} {kind : Kind}
  {p d k op arg lift : Nat}

private theorem app_shape (guard : σ.floor+4 ≤ σ.sp) :
    ∃ ds bs x f es, σ = ⟨ds,bs,x :: f :: es⟩ := by
  obtain ⟨ds,bs,_|⟨x,_|⟨f,es⟩⟩⟩ := σ
  · simp [State.sp] at guard; omega
  · simp [State.sp] at guard
  · exact ⟨_,_,_,_,_,rfl⟩

private theorem applied (ds bs x f es y) :
    regs ((State.mk ds bs es).push y) = (regs ⟨ds,bs,x :: f :: es⟩).applied := by
  rw [regs_push]
  simp only [regs,Regs.push,Regs.applied,State.sp,State.floor,List.length_cons]
  congr 1

private theorem result_type (ptr : Ptr s.len (s.mem (p+1))) (lo : 100000 ≤ p)
    (cap : p ≤ 524282) (lift) : Resumes s p ⟨4,0,0,lift⟩
      (.rewrite ⟨s.mem (s.mem (p+1)+2),s.mem (p+2),0,lift⟩) := by
  intro t old same
  change some (Job.rewrite ⟨t.mem (t.mem (p+1)+2),t.mem (p+2),0,lift⟩) = _
  rw [same (p+1) (.inr (by omega)) (by omega),old.same _ ptr 2 (by decide),
    same (p+2) (.inr (by omega)) (by omega)]

theorem app_action (h : Layout s σ d) (cap : σ.sp ≤ 524282) (guard : σ.floor+4 ≤ σ.sp)
    (pos : p = σ.sp-4) (pi : s.mem (s.mem (p+1)) = 2)
    (compare : s.mem (s.mem (p+1)+1) = s.mem (p+3)) (word : lift < 2^64)
    (path : Push s p ⟨4,0,0,lift⟩ (.intern ⟨4,s.mem p,s.mem (p+2)⟩) u k) :
    Reflects s σ 6 0 u (regs σ).applied (d+k) := by
  obtain ⟨ds,bs,⟨x,ty⟩,⟨f,ft⟩,es,rfl⟩ := app_shape guard
  have loc : p = (State.mk ds bs es).sp := by
    simp only [State.sp,State.floor,List.length_cons] at pos ⊢; omega
  have lo : 100000 ≤ p := loc.symm ▸ sp_min _
  have hi : p ≤ 524282 := by omega
  have fn : Cells s p ⟨f,ft⟩ := by rw [loc]; exact h.stack.2.1
  have val : Cells s (p+2) ⟨x,ty⟩ := by
    have atTop := h.stack.1
    rw [above_cons] at atTop
    rw [loc]; exact atTop
  obtain ⟨a,b,shape,dom,cod⟩ := fn.type.asPi pi
  have same : ty.same a = true := val.type.same dom compare.symm
  have args : Admissible s.len (.intern ⟨4,s.mem p,s.mem (p+2)⟩) :=
    ⟨by simp,fn.term.ptr,val.term.ptr⟩
  have sub : Admissible s.len (.rewrite ⟨s.mem (s.mem (p+1)+2),s.mem (p+2),0,lift⟩) :=
    ⟨cod.ptr,.inr val.term.ptr,by simp,word⟩
  have post := path.returns h.ready lo hi args sub (result_type fn.type.ptr lo hi lift)
  have arg := (val.term.stored h.ready.heap).old post.toOld
  obtain ⟨y,yCell,app⟩ := post.term.app ((fn.term.stored h.ready.heap).old post.toOld) arg
  obtain ⟨z,zCell,rew⟩ := post.type.subst ((cod.stored h.ready.heap).old post.toOld) arg
  let out : Entry := ⟨y,z⟩
  have cell : Cells u p out := ⟨yCell.rep,zCell.rep⟩
  have w := post.toWrites
  rw [loc] at w hi lo cell
  refine w.reflects (by omega) (by omega) (step_iff.mpr ⟨cap,?_⟩)
    (applied _ _ _ _ _ out) (h.pop.pop.push hi w cell)
  change ft = .pi a b at shape
  rw [shape,TermKernel.dispatch,State.apply]
  dsimp only
  rw [ite_eq_left same]
  exact Option.bind_eq_some_iff.mpr ⟨y,app,Option.bind_eq_some_iff.mpr ⟨z,rew,rfl⟩⟩

private theorem commit_shape (ctx : context σ.binders = 50000) (exactly : σ.sp = 100004) :
    ∃ ds w t, σ = ⟨ds,[],[w,t]⟩ := by
  obtain ⟨ds,bs,es⟩ := σ
  have nil : bs = [] := List.length_eq_zero_iff.mp (by simp only [context] at ctx; omega)
  subst bs
  have size : es.length = 2 := by
    change 100000 + 2*es.length = 100004 at exactly; omega
  obtain _ | ⟨w,_ | ⟨t,es⟩⟩ := es
  · simp at size
  · simp at size
  have rest : es = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at size; omega)
  exact ⟨ds,w,t,by rw [rest]⟩

theorem Globals.append {decl : Decl} (table : Globals s ds)
    (new : Cells s (root (ds.length+ds.length)) ⟨decl.witness,decl.target⟩) :
    Globals s (ds ++ [decl]) := by
  intro i d hit
  by_cases lt : i < ds.length
  · rw [List.getElem?_append_left lt] at hit
    exact table hit
  have le := (List.getElem?_eq_some_iff.mp hit).1
  rw [List.length_append,List.length_singleton] at le
  have eq : i = ds.length := by omega
  subst i
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hit
  cases hit; exact new

theorem commit_action (h : Layout s σ d) (cap : σ.sp ≤ 524282)
    (ctx : context σ.binders = 50000) (exactly : σ.sp = 100004)
    (space : σ.globals.length < 16384) (sort : s.mem (s.mem 100001) = 0)
    (prop : kind = .thm → s.mem (s.mem 100001+1) = 0)
    (compare : s.mem 100000 = s.mem 100003) :
    Reflects s σ kind.opcode 0 (commitWords s σ.globals.length) (regs σ).committed d := by
  obtain ⟨ds,⟨w,ty⟩,⟨a,t⟩,rfl⟩ := commit_shape ctx exactly
  change ds.length < 16384 at space
  have target : Cells s 100000 ⟨a,t⟩ := h.stack.2.1
  have proof : Cells s 100002 ⟨w,ty⟩ := h.stack.1
  let level := s.mem (s.mem 100001+1)
  let decl : Decl := ⟨kind,level,a,w⟩
  have typeEq : ty = a := Term.same_iff.mp (proof.type.same target.term compare.symm)
  have sortEq : t = .sort level := target.type.asSort sort
  let dest := 10000+ds.length+ds.length
  have lo : 10000 ≤ dest := by unfold dest; omega
  have hi : dest+2 ≤ 42768 := by unfold dest; omega
  have write := put2_writes h.ready (.inl (show 9902 ≤ dest ∧ dest < 75000 by omega))
    (.inl (by omega)) (s.mem 100002) (s.mem 100000)
  have cell := put2_cells (e := ⟨w,a⟩) write proof.term target.term
  have address : root (ds.length+ds.length) = dest := by unfold root dest; omega
  have old : Globals (commitWords s ds.length) ds := h.globals.old write.toOld (by
    change Between _ _ 10000 (root (ds.length+ds.length)); rw [address]
    exact fun _ l hi => write.frame _ (.inl (by omega)) (.inl hi))
  have table := old.append (decl := decl) (by rw [address]; exact cell)
  have done : Layout (commitWords s ds.length) ⟨ds ++ [decl],[],[]⟩ d :=
    ⟨write.ready,by simp; omega,by simp,by change 100000 ≤ 524284; decide,table,trivial,trivial⟩
  refine write.reflects (by omega) (by omega) (commit_iff.mpr
    ⟨cap,rfl,space,a,w,level,?_,prop,rfl⟩) ?_ done
  · rw [typeEq,sortEq]
  · simp [regs,Regs.committed,State.sp,State.floor]

/-- All nine legal wire opcodes. There are no premises concerning a new
heap, a successful `TermKernel` step, type equality or a supplied decode
of any output address. The pre-layout need not even be well typed. -/
theorem Action.refines (path : Action s (regs σ) op arg u r k) (h : Layout s σ d)
    (cap : σ.sp ≤ 524282) : Reflects s σ op arg u r (d+k) := by
  cases path with
  | sort small push => exact sort_action h cap small push
  | localVar nz small inside push => exact local_action h cap nz small inside push
  | global nz le => exact global_action h cap nz le
  | bind guard depth sort => exact bind_action h cap guard depth sort
  | pi ctx only sort push => exact pi_action h cap ctx only sort push
  | lam ctx only push => exact lam_action h cap ctx only push
  | app guard pos pi eq fit push => exact app_action h cap guard pos pi eq fit push
  | commit ctx two space sort prop eq => exact commit_action h cap ctx two space sort prop eq

end FormLang.Stage2.TermHeap
