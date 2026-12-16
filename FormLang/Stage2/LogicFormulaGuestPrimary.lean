import FormLang.Stage2.LogicFormulaGuestLeaf

/-! Recover the `primary` production. `forall` and parentheses both recurse
at loose precedence. The former installs a nonzero full trie address as
binder, the latter preserves the current scope and consumes a closing `)`. -/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Scope Bytes ascii)

variable {addr : Names} {d : Pass} {sc : Scope} {xs : List Raw} {s : St}
  {f : Table} {n : Nat} {w : Bytes}

private theorem parens_primary (C : Context addr) (rec : Climber addr n)
    (m : Input addr d sc (.good .left :: xs) s f) (l : Level (n+1) s) (ok : ¬Rejected B.formula s) :
    Primary addr d n sc (.good .left :: xs) s f := by
  have push := Push.parens s
  have pre := parens_run l.room m.tape.head
  have start := push.input l m (m.binding.same rfl) m.tape.tail
  obtain ⟨t,g,x,ys,inner,child⟩ := push.child l rec start (noReject ok pre)
  have run := pre.trans inner
  obtain ⟨close,tail⟩ := close_run child.out.pending (noReject ok run) child.op
  obtain ⟨rest,rfl⟩ := child.out.tape.mark C.dict (t := .right) rfl close
  have post : Input addr d sc rest (shift (pop t)) g :=
    child.out.regs rfl rfl rfl rfl rfl rfl rfl (child.out.binding.same rfl) child.out.tape.tail
  have stay := child.pop m post.binding (.same rfl rfl rfl rfl) rfl rfl
  refine ⟨_,g,x,rest,run.trans tail,stay,post,child.guard,child.value,?_⟩
  intro more good
  obtain ⟨ts,eq,h⟩ := child.parse (.right :: more) (by rw [good]; rfl)
  exact ⟨.left :: ts,by rw [eq]; rfl,.parens h⟩

private theorem all_primary (C : Context addr) (rec : Climber addr n)
    (m : Input addr d sc (.good (.name w) :: xs) s f)
    (l : Level (n+1) s) (ok : ¬Rejected B.formula s) (all : Tactics.key s = 3534730327660) :
    Primary addr d n sc (.good (.name w) :: xs) s f := by
  have kw := (m.keyword C .all).mp all
  subst w
  have pre := forall_run l.room (m.tape.bound C.dict) all
  obtain ⟨free,name,dot⟩ := binder_guards (s := named s) m.pending (noReject ok pre)
  have outer : sc = .outer := by
    cases sc with
    | outer => rfl
    | bound => exact False.elim (m.binding.1 (m.binding.2.symm.trans free))
  subst sc
  obtain ⟨i,xs,rfl⟩ := m.tape.tail.name name
  obtain ⟨rest,rfl⟩ := m.tape.tail.tail.mark C.dict (t := .dot) rfl dot
  have enter := pre.trans (binder_run free name dot)
  have live := m.tape.tail.live
  have push := Push.binder s
  have start := push.input l m (sc' := .bound i) ⟨live,m.tape.tail.head⟩ m.tape.tail.tail.tail
  obtain ⟨t,g,x,ys,inner,child⟩ := push.child l rec start (noReject ok enter)
  have run := (enter.trans inner).trans (quantify_run child.op)
  have req : Input addr d .outer ys (allReq t) g :=
    child.out.regs rfl rfl rfl rfl rfl rfl rfl rfl child.out.tape
  have stay := child.pop m req.binding (.same rfl rfl rfl rfl) rfl rfl
  have tag : (allReq t).regs R.tag = 3 := child.op
  obtain ⟨u,h,path,ready,ret⟩ := C.call req.ready (r := 0) (child.value.root req.ready.inv)
    (by rw [tag]; decide) (by change 0 < 1943216; decide) rfl (noReject ok run)
  have bs := req.binders.insert ret tag rfl child.value
  have row : Hit h 3 (t.regs R.node) 0 (u.regs R.node) := tag ▸ returned_hit ret
  refine ⟨u,h,.extra x,ys,run.trans path,stay.trans (.returned req.ready ret),
    req.returned ready ret bs,Guard.move child.guard rfl (returned_saved ret _ (by decide) (by decide)),
    .all live (child.value.grow ret.extendsTable) row,?_⟩
  intro more good
  obtain ⟨ts,eq,body⟩ := child.parse more good
  exact ⟨.name (ascii "forall") :: .name i :: .dot :: ts,by rw [eq]; rfl,.all body⟩

/-- Every non-rejected formula entry reaches `suffix` with a primary.
The only induction hypothesis is the smaller-depth execution property. -/
theorem primary (C : Context addr) (rec : Climber addr n)
    (m : Input addr d sc xs s f) (l : Level (n+1) s) (ok : ¬Rejected B.formula s) :
    Primary addr d n sc xs s f := by
  by_cases left : word s = 40
  · obtain ⟨xs,rfl⟩ := m.tape.mark C.dict (t := .left) rfl left
    exact parens_primary C rec m l ok
  obtain ⟨w,xs,rfl⟩ := m.tape.name (name_guard m.pending ok left)
  by_cases all : Tactics.key s = 3534730327660
  · exact all_primary C rec m l ok all
  by_cases holds : Tactics.key s = 19561919091
  · by_cases br : look s = 91
    · exact ledger_primary C m l ok holds br
    exact atom_primary C m l ok all (.inr br)
  exact atom_primary C m l ok all (.inl holds)

end FormLang.Stage2.LogicParserGuest.Climb
