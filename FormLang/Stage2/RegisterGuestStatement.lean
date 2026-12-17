import FormLang.Stage2.RegisterGuestDispatch
import FormLang.Stage2.RegisterGuestBranch
import FormLang.Stage2.RegisterGuestExprScalar
import FormLang.Stage2.RegisterGuestVector

/-!
# All statement forms of the running assembler

The common dispatch takes place on the original LF. The postcondition is
an append to two independent streams, and a single optional binding at the
old PC. Label references are interned but need not have a definition yet.
-/
namespace FormLang.Stage2.RegisterGuest.Body
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost
open Dispatch
open SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St} {c : Stmt ns.length vs.length}


def marked (s : St) (d : Dict) : Option Bytes → St
  | none => start s
  | some x => store (start s) (d x + 4) (s.regs R.pc)

structure Input (d : Dict) (ns vs : Names) (ts : MarkedRow) (s : St) : Prop where
  sym : Symbols d ns vs s.mem
  keys : Keys d s.mem
  lf : s.mem (s.regs R.p) = 10
  tape : Tape d s.mem (pos s) (ts ++ [RegisterGuest.lf])
  count : s.regs R.count = ns.length
  lo : 1500000 ≤ pos s
  pc : 10000 ≤ s.regs R.pc
  clo : 1048576 ≤ s.regs R.cursor
  chi : s.regs R.cursor + 4 ≤ 1500000

structure Step (d : Dict) {n m} (c : Stmt n m) (ts : MarkedRow) (s t : St) : Prop where
  path : Run B.next_line s B.next_line t
  emitted : Emitted (marked s d c.binds) t ts (Wire.words d (Wire.stmt c)) c.record
  reference : ∀ x, c.uses = some x → d x ≠ 0
  binder : ∀ x, c.binds = some x → d x ≠ 0

theorem label_info {x : Bytes} (a : Input d ns vs ts s)
    (form : NamedControl.Form ns ts (.label x)) (room : s.regs R.pc < 75536) :
    Dispatch.Name s ∧ Dispatch.tag s = d x ∧ d x ≠ 0 ∧ s.mem (pos s + 3) = 58 ∧
      s.mem (pos s + 4) = 0 := by
  change ts = [(.name x, false), (.sym 58, false)] at form
  subst ts
  obtain ⟨first,tail⟩ := a.tape
  obtain ⟨name,nz⟩ := first.name
  have hi : 2000000 ≤ s.mem (pos s) := name.symm ▸ (a.sym.bounds x nz).1
  exact ⟨⟨⟨a.lf,room⟩,hi,first.gap⟩,name,nz,tail.1.code,tail.1.gap⟩

theorem label_step {x : Bytes} (a : Input d ns vs ts s)
    (form : NamedControl.Form ns ts (.label x)) (room : s.regs R.pc < 75536)
    (empty : s.mem (d x + 4) = 0) :
    ∃ t, Step d (n := ns.length) (m := vs.length) (.control (.label x)) ts s t := by
  obtain ⟨head,name,nz,colon,tight⟩ := label_info a form room
  have path := bind_label head colon tight (by rw [name]; exact empty)
  rw [name] at path
  change ts = [(.name x, false), (.sym 58, false)] at form
  subst ts
  refine ⟨_,path,⟨rfl,rfl,rfl,rfl,rfl,At_nil _ _,At_nil _ _,fun _ _ _ _ => rfl⟩,?_,?_⟩
  · intro _ h; contradiction
  · intro y eq; cases (Option.some.inj (show some x = some y from eq)); exact nz


/-- The label field is checked before any following instruction. -/
theorem label_reject {x : Bytes} (a : Input d ns vs ts s)
    (form : NamedControl.Form ns ts (.label x)) (room : s.regs R.pc < 75536)
    (used : s.mem (d x + 4) ≠ 0) : Run B.next_line s B.halt (start s) := by
  obtain ⟨head,name,_,colon,tight⟩ := label_info a form room
  exact duplicate head colon tight (by rw [name]; exact used)

theorem Input.conditional {x : Bytes} {test : NamedControl.Test ns.length} (a : Input d ns vs ts s)
    (form : NamedControl.Form ns ts (.branch test x))
    (room : s.regs R.pc < 75536) : Run B.next_line s B.condition (start s) ∧ d x ≠ 0 := by
  obtain ⟨name,tight,other,nz⟩ := Branch.condition_head a.sym a.tape form
  have testTag : Dispatch.tag s = s.mem 1500003 := name.trans a.keys.ifKey.symm
  have notGo : Dispatch.tag s ≠ s.mem 1500006 := by
    rw [testTag,a.keys.ifKey,a.keys.gotoKey,ne_eq,a.sym.name_eq a.keys.ifKey_ne]; decide
  have hi : 2000000 ≤ s.mem (pos s) := by rw [name]; exact (a.sym.bounds _ a.keys.ifKey_ne).1
  exact ⟨condition ⟨⟨a.lf,room⟩,hi,tight⟩ other notGo testTag,nz⟩

theorem Input.direct {x : Bytes} (a : Input d ns vs ts s) (form : NamedControl.Form ns ts (.jump x))
    (room : s.regs R.pc < 75536) : Run B.next_line s B.jump (start s) ∧ d x ≠ 0 := by
  obtain ⟨name,tight,other,nz⟩ := Branch.jump_head a.sym a.tape form
  have hi : 2000000 ≤ s.mem (pos s) := by rw [name]; exact (a.sym.bounds _ a.keys.gotoKey_ne).1
  exact ⟨jump ⟨⟨a.lf,room⟩,hi,tight⟩ other (name.trans a.keys.gotoKey.symm),nz⟩

theorem Input.assign {dst : Fin ns.length} {e : NamedScalar.Expr ns.length true}
    (a : Input d ns vs ts s) (form : NamedControl.Form ns ts (.scalar (.assign dst e)))
    (room : s.regs R.pc < 75536) : Run B.next_line s B.assignment (assignStart (start s) dst.val) := by
  obtain ⟨hi,tight,other,go,test,field⟩ := assign_head dst e a.sym a.keys a.tape form
  exact scalar ⟨⟨⟨a.lf,room⟩,hi,tight⟩,other,go,test⟩ field (by have := a.sym.table.2.1; omega)

private theorem branch_step {x : Bytes} {test : NamedControl.Test ns.length} (a : Input d ns vs ts s)
    (form : NamedControl.Form ns ts (.branch test x))
    (room : s.regs R.pc + 4*(Cmd.branch test x).width < 75536) (ok : test.ok = true) :
    ∃ t, Step d (m := vs.length) (.control (.branch test x)) ts s t := by
  obtain ⟨edge,nz⟩ := a.conditional form (by omega)
  obtain ⟨t,run,out⟩ := Branch.condition (s := start s) expr_operand a.sym a.keys a.tape form
    a.count a.lo a.pc room ok
  refine ⟨_,edge.trans run,out,?_,fun _ h => nomatch h⟩
  intro y eq; cases (Option.some.inj (show some x = some y from eq)); exact nz

theorem step (a : Input d ns vs ts s) (form : NamedVector.Form ns vs ts c) (ok : c.ok = true)
    (room : s.regs R.pc + 4*c.width < 75536) (fresh : ∀ x, c.binds = some x → s.mem (d x + 4) = 0) :
    ∃ t, Step d c ts s t := by
  have h : Dispatch.Line s := ⟨a.lf,by omega⟩
  cases c with
  | vector v =>
    have edge := vector_edge v h a.sym a.keys a.tape form
    obtain ⟨_,run,out⟩ := vector_run_live (s := start s) v a.sym a.tape form ok a.lo a.pc room
      a.clo a.chi a.count rfl
    exact ⟨_,edge.trans run,out,(fun _ h => nomatch h),fun _ h => nomatch h⟩
  | control cmd =>
    change NamedControl.Form ns ts cmd at form
    cases cmd with
    | label x => exact label_step a form h.room (fresh x rfl)
    | branch => exact branch_step a form room ok
    | jump x =>
      obtain ⟨edge,nz⟩ := a.direct form h.room
      obtain ⟨_,run,out⟩ := Branch.jump (s := start s) a.sym a.tape form
      refine ⟨_,edge.trans run,out,?_,fun _ h => nomatch h⟩
      intro y eq; cases (Option.some.inj (show some x = some y from eq)); exact nz
    | scalar l =>
      cases l with
      | assign dst e =>
        have edge := a.assign form h.room
        obtain ⟨_,run,out⟩ := scalar_assign (s := start s) dst e a.sym a.tape form a.count a.lo a.pc room ok
        exact ⟨_,edge.trans run,out,(fun _ h => nomatch h),fun _ h => nomatch h⟩
      | store addr val =>
        obtain ⟨hit,tight⟩ := scalar_head addr val a.sym a.keys a.tape form
        obtain ⟨_,run,out⟩ := scalar_store (s := start s) addr val a.sym a.tape form a.count a.lo a.pc room ok
        exact ⟨_,(store_edge h hit tight).trans run,out,(fun _ h => nomatch h),fun _ h => nomatch h⟩

end FormLang.Stage2.RegisterGuest.Body
