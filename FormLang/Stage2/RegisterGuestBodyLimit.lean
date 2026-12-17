import FormLang.Stage2.RegisterGuestBody
import FormLang.Stage2.RegisterGuestBranchRefuse
import FormLang.Stage2.RegisterGuestExprScalarRefuse
import FormLang.Stage2.RegisterGuestVectorRefuse

/-!
# A statement failing any first-pass resource guard stops the assembler

The source check at the start of a line is strict. Some final operations
advance the PC without checking it. For such instructions the *following*
LF guard is the point of refusal. No absence of scratch writes is assumed.
-/
namespace FormLang.Stage2.RegisterGuest.Body
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost
open Dispatch
open SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St} {c : Stmt ns.length vs.length}
variable {rs : List MarkedRow} {n m entry : Nat} {r : Stmt n m} {rows : List Wire.Row}
  {ws : List Nat} {tab : NamedControl.Table} {names : List Bytes}
variable {ss : List (Stmt ns.length vs.length)}
open Pass (Rejected)

def Refusal (s : St) : Prop := ∃ t, Run B.next_line s B.halt t ∧
  t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287

theorem Refusal.rejected (h : Refusal s) (split : s.mem 524285 = 0) (total : s.mem 524287 = 0) :
    Rejected B.next_line s := by
  obtain ⟨_,path,a,b⟩ := h
  exact ⟨_,path,a.trans split,b.trans total⟩

theorem refused {q : Cursor} (pre : Run B.next_line s q t) (same : t.mem = s.mem)
    (bad : ∃ u, Run q t B.halt u ∧ u.mem 524285 = t.mem 524285 ∧ u.mem 524287 = t.mem 524287) :
    Refusal s := by
  obtain ⟨_,run,h,j⟩ := bad
  exact ⟨_,pre.trans run,h.trans (congrFun same _),j.trans (congrFun same _)⟩

theorem jump_full {x : Bytes} (a : Input d ns vs ts s) (form : NamedControl.Form ns ts (.jump x))
    (prior : s.regs R.pc < 75536) (bad : 75536 ≤ s.regs R.pc + 4) : Refusal s := by
  obtain ⟨edge,_⟩ := a.direct form prior
  obtain ⟨t,path,h⟩ := Branch.jump (s := start s) a.sym a.tape form
  have pc : t.regs R.pc = s.regs R.pc + 4 := h.pc
  have cursor : t.regs R.cursor = s.regs R.cursor := h.cursor
  have top := a.chi
  have posn : t.regs R.p = pos s + 3*ts.length := h.p
  have newline : t.mem (t.regs R.p) = 10 := by
    rw [posn,h.above (by omega) (by omega) _ (by have := a.lo; omega)]
    exact (Tape.append_iff.mp a.tape).2.1.code
  have kept (i : Nat) (lo : 524285 ≤ i) (hi : i ≤ 524287) : t.mem i = s.mem i := by
    have bound : 1048576 ≤ (start s).regs R.cursor := a.clo
    exact h.same _ (.inr (by omega)) (.inr (by omega)) (.inl (by omega))
  exact ⟨_,edge.trans (path.trans (full newline (by omega))),kept _ (by decide) (by decide),
    kept _ (by decide) (by decide)⟩

theorem limit (a : Input d ns vs ts s) (form : NamedVector.Form ns vs ts c)
    (prior : s.regs R.pc < 75536) (bad : ¬(s.regs R.pc + 4*c.width < 75536 ∧ c.ok = true)) :
    Refusal s := by
  have h : Dispatch.Line s := ⟨a.lf,prior⟩
  cases c with
  | vector v =>
    have edge := vector_edge v h a.sym a.keys a.tape form
    exact refused edge rfl (vector_refuse (s := start s) v a.sym a.tape form a.lo a.pc prior
      a.clo a.chi a.count rfl bad)
  | control cmd =>
    change NamedControl.Form ns ts cmd at form
    cases cmd with
    | label x => exact False.elim (bad ⟨prior,rfl⟩)
    | jump x => exact jump_full a form prior (Nat.le_of_not_lt fun z => bad ⟨z,rfl⟩)
    | branch test x =>
      exact refused (a.conditional form prior).1 rfl (branch_refuse (s := start s) a.sym a.keys
        a.tape form a.count a.lo a.pc bad)
    | scalar l =>
      cases l with
      | assign dst e =>
        exact refused (a.assign form prior) rfl (scalar_assign_refuse (s := start s) dst e a.sym
          a.tape form a.count a.lo a.pc bad)
      | store addr val =>
        obtain ⟨bracket,tight⟩ := scalar_head addr val a.sym a.keys a.tape form
        exact refused (store_edge h bracket tight) rfl (scalar_store_refuse (s := start s) addr val
          a.sym a.tape form a.count a.lo a.pc bad)


theorem repeat_label (a : Input d ns vs ts s) (form : NamedVector.Form ns vs ts c)
    (prior : s.regs R.pc < 75536) (bad : ¬∀ x, c.binds = some x → s.mem (d x + 4) = 0) : Refusal s := by
  cases c with
  | vector => exact False.elim (bad fun _ h => nomatch h)
  | control cmd =>
    cases cmd with
    | label x =>
      have used : s.mem (d x + 4) ≠ 0 := by
        intro free
        apply bad
        intro y hit; cases (Option.some.inj (show some x = some y from hit)); exact free
      exact ⟨_,label_reject a form prior used,rfl,rfl⟩
    | _ => exact False.elim (bad fun _ h => nomatch h)

/-- There is no output-length, link-success or final-layout hypothesis in
this one-line dichotomy. Reaching the next line with a PC that immediately
refuses is accounted for in the rejection alternative. -/
theorem step_or_halt (a : Input d ns vs ts s) (form : NamedVector.Form ns vs ts c) :
    (∃ t, Step d c ts s t ∧ t.regs R.pc < 75536 ∧ c.Safe ∧
      ∀ x, c.binds = some x → s.mem (d x + 4) = 0) ∨ Refusal s := by
  by_cases prior : s.regs R.pc < 75536
  · by_cases good : s.regs R.pc + 4*c.width < 75536 ∧ c.ok = true
    · by_cases fresh : ∀ x, c.binds = some x → s.mem (d x + 4) = 0
      · obtain ⟨t,h⟩ := step a form good.2 good.1 fresh
        exact .inl ⟨_,h,by rw [h.pc]; exact good.1,(c.ok_iff a.sym.table.2.1).mp good.2,fresh⟩
      · exact .inr (repeat_label a form prior fresh)
    · exact .inr (limit a form prior good)
  · exact .inr ⟨_,full a.lf (by omega),rfl,rfl⟩

end FormLang.Stage2.RegisterGuest.Body
