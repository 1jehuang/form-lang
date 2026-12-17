import FormLang.Stage2.RegisterGuestBodyDecision
import FormLang.Stage2.RegisterGuestMalformedBranch
import FormLang.Stage2.RegisterGuestMalformedExpr

/-!
# Invalid starts, labels, names and scalar assignments

These proofs invert the *physical* tests in the dispatcher. A name may be
a label regardless of its register home or keyword spelling. A valid
label with a nonempty suffix first changes the trie, then fails the LF
test on the next iteration. The two publication fields remain unchanged.
-/
namespace FormLang.Stage2.RegisterGuest.Body
open NamedParse (Names Bytes gotoKey ifKey)
open NamedControl (MarkedRow Cmd ptr)
open NamedVector (Stmt)
open SelfHost
open Dispatch
open SelfHost.Stage1

variable {d : Dict} {ns vs : Names} {ts : MarkedRow} {s t : St} {c : Stmt ns.length vs.length}
open NamedParse (Token)
open ExprExec.Malformed (punctuation nonlf)


def Clean (ts : MarkedRow) := ∀ t ∈ ts, t.1 ≠ Token.eol

def Invalid (ns vs : Names) (ts : MarkedRow) := ¬∃ c, NamedVector.Form ns vs ts c

theorem Clean.tail {tok} (clean : Clean (tok :: ts)) : Clean ts := List.forall_mem_cons.mp clean |>.2

theorem Input.untag (a : Input d ns vs ts s) (name : Dispatch.Name s) :
    ∃ x us, ts = (.name x,false) :: us ∧ Dispatch.tag s = d x ∧ d x ≠ 0 := by
  have hi := name.high
  have tight := name.tight
  unfold Dispatch.tag at hi
  cases ts with
  | nil =>
    have neg : s.mem (pos s) = 10 := a.tape.1.code
    omega
  | cons t ts =>
    obtain ⟨tok,g⟩ := t
    have gap := a.tape.1.gap
    cases g with
    | true => rw [tight] at gap; contradiction
    | false =>
      rw [a.tape.1.code] at hi
      cases tok with
      | name x => exact ⟨x,ts,rfl,a.tape.1.name⟩
      | lit => change 2000000 ≤ 1 at hi; omega
      | eol => change 2000000 ≤ 10 at hi; omega
      | sym c =>
        have bound : c ≤ 127 := a.tape.1.ok.2
        change 2000000 ≤ c at hi; omega

theorem label_bad (a : Input d ns vs ts s) (name : Dispatch.Name s) (colon : s.mem (pos s + 3) = 58)
    (clean : Clean ts) (bad : Invalid ns vs ts)
    (limit : pos s + 3 * ts.length < 2000000) : Refusal s := by
  by_cases tight : s.mem (pos s + 4) = 0
  · by_cases free : s.mem (Dispatch.tag s + 4) = 0
    · obtain ⟨x,us,rfl,word,nz⟩ := a.untag name
      obtain ⟨g,rest,rfl⟩ := punctuation a.sym a.tape.2 colon (by decide) (by decide)
      have gap : s.mem (pos s + 4) = g.toNat := a.tape.2.1.gap
      have off : g = false := by cases g <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> omega
      subst g
      cases rest with
      | nil => exact False.elim (bad ⟨.control (.label x),rfl⟩)
      | cons tok ts =>
        have ne := nonlf a.sym a.tape.2.2.1 (clean.tail.tail tok (List.mem_cons_self ..))
        simp only [List.length_cons] at limit
        have addr : 2000000 ≤ Dispatch.tag s := name.high
        have miss : (bind s (Dispatch.tag s)).mem (pos s + 6) ≠ 10 := by
          change Isa.upd s.mem (Dispatch.tag s + 4) _ _ ≠ 10
          rw [Isa.upd,ite_eq_right (by omega)]; exact ne
        refine ⟨_,(bind_label name colon tight free).trans (Run.yes (l := .halt) (decide_eq_true miss) Run.refl),?_,?_⟩
        · exact ite_eq_right (show 524285 ≠ Dispatch.tag s + 4 by omega)
        · exact ite_eq_right (show 524287 ≠ Dispatch.tag s + 4 by omega)
    · exact ⟨_,duplicate name colon tight free,rfl,rfl⟩
  · exact ⟨_,(Dispatch.label name colon).trans (Run.yes (l := .halt) (decide_eq_true tight) Run.refl),rfl,rfl⟩


theorem scalar_bad (a : Input d ns vs ts s) (home : Home s)
    (nz : s.mem (Dispatch.tag s + 3) ≠ 0) (small : s.mem (Dispatch.tag s + 3) < 33)
    (clean : Clean ts) (bad : Invalid ns vs ts) : Refusal s := by
  obtain ⟨x,us,rfl,word,known⟩ := a.untag home.toName
  obtain ⟨dst,hit,addr⟩ := (a.sym.lookup_scalar known).mp (by rw [←word]; exact ⟨nz,small⟩)
  have field : s.mem (Dispatch.tag s + 3) = dst.val + 1 := by rw [word] at nz ⊢; omega
  have edge := Dispatch.scalar home field (by have := a.sym.table.2.1; omega)
  by_cases eq : s.mem (pos s + 3) = 61
  · obtain ⟨g,rest,rfl⟩ := punctuation a.sym a.tape.2 eq (by decide) (by decide)
    have no : ¬∃ e : NamedScalar.Expr ns.length true, NamedControl.erase rest = NamedParse.expression ns e := by
      rintro ⟨e,spell⟩
      refine bad ⟨.control (.scalar (.assign dst e)),rfl,?_⟩
      rw [NamedParse.statement_assign,← spell,← (NamedParse.resolve_iff a.sym.table.1 x dst).mp hit]
      rfl
    let u := setReg (assignStart (start s) dst.val) R.p (pos s + 3 + 3)
    have run : Run B.assignment (assignStart (start s) dst.val) B.expression u :=
      Run.no (decide_eq_false (not_not_intro eq)) (Run.assign (Run.label Run.refl))
    exact refused (edge.trans run) rfl (expr_assign_malformed (s := u) a.sym a.tape.2.2
      (show 1500000 ≤ pos s + 3 + 3 by have := a.lo; omega) a.pc clean.tail.tail rfl no)
  · exact ⟨_,edge.trans (Run.yes (l := .halt) (decide_eq_true eq) Run.refl),rfl,rfl⟩

theorem goto_bad (a : Input d ns vs ts s) (name : Dispatch.Name s) (other : s.mem (pos s + 3) ≠ 58)
    (go : Dispatch.tag s = s.mem 1500006) (clean : Clean ts) (bad : Invalid ns vs ts) : Refusal s := by
  obtain ⟨x,us,rfl,word,known⟩ := a.untag name
  have self : x = gotoKey := (a.sym.name_eq known).mp (word.symm.trans (go.trans a.keys.gotoKey))
  subst x
  have no : ¬ ∃ x, us = [(.name x,true)] := by
    rintro ⟨x,rfl⟩; exact bad ⟨.control (.jump x),rfl⟩
  exact refused (jump name other go) rfl (jump_tail_malformed (s := start s) (g := false)
    a.sym a.tape clean.tail a.lo (show s.regs R.pc < 75696 by have := name.room; omega) no)

theorem if_bad (a : Input d ns vs ts s) (name : Dispatch.Name s) (other : s.mem (pos s + 3) ≠ 58)
    (go : Dispatch.tag s ≠ s.mem 1500006) (test : Dispatch.tag s = s.mem 1500003)
    (clean : Clean ts) (bad : Invalid ns vs ts) : Refusal s := by
  refine refused (condition name other go test) rfl (branch_malformed (s := start s) a.sym a.keys
    a.tape clean a.lo a.pc rfl name.tight (test.trans a.keys.ifKey) ?_)
  rintro ⟨lhs,x,form⟩; exact bad ⟨.control (.branch lhs x),form⟩

end FormLang.Stage2.RegisterGuest.Body
