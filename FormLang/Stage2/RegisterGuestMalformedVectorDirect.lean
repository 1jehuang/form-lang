import FormLang.Stage2.RegisterGuestVectorRefuse
import FormLang.Stage2.RegisterGuestMalformedExprAtom

/-!
# Malformed register-only vector operands

The physical tests for a vector source must identify a declared vector,
not just a high dictionary address. A correct last operand followed by
junk fails at `reserve`, before the assembler writes the record. These
paths preserve all memory, unlike an attempted load address.
-/
namespace FormLang.Stage2.RegisterGuest.MalformedVector
open NamedControl (Marked MarkedRow erase gap)
open NamedParse (Names Token)
open NamedVector (Action Rhs rhsTokens literalOK)
open VectorExec

variable {d : Dict} {ns vs : Names} {m : Nat → Nat} {p : Nat} {s t : St}
  {ts : MarkedRow} {tok : Marked}

structure Input (d : Dict) (ns vs : Names) (m : Nat → Nat) (p : Nat) (ts : MarkedRow) : Prop where
  sym : Symbols d ns vs m
  tape : Tape d m p (ts ++ [lf])
  clean : ∀ tok ∈ ts, tok.1 ≠ Token.eol

theorem Input.tail (h : Input d ns vs m p (tok :: ts)) : Input d ns vs m (p+3) ts :=
  ⟨h.sym,h.tape.2,fun x mem => h.clean x (.tail _ mem)⟩

/-- An LF read on a clean physical line must be the appended sentinel. -/
theorem Input.ended (h : Input d ns vs m p ts) (line : m p = 10) : ts = [] := by
  cases ts with
  | nil => rfl
  | cons tok ts =>
    obtain ⟨tok,g⟩ := tok
    rw [h.tape.1.code] at line
    cases tok with
    | name x =>
      have := (h.sym.bounds x h.tape.1.ok).1
      change d x = 10 at line
      omega
    | lit => exact False.elim ((by decide : (1 : Nat) ≠ 10) line)
    | sym k =>
      have lo : 32 < k := h.tape.1.ok.1
      change k = 10 at line
      omega
    | eol => exact False.elim (h.clean _ (.head _) rfl)

theorem Input.vector_name (h : Input d ns vs m p ts) (high : 2000000 ≤ m p)
    (field : 33 ≤ m (m p + 3)) : ∃ i : Fin vs.length, ∃ g us, ts = (.name (vs.get i),g) :: us := by
  cases ts with
  | nil =>
    have line : m p = 10 := h.tape.1.code
    omega
  | cons tok ts =>
    obtain ⟨tok,g⟩ := tok
    rw [h.tape.1.code] at high field
    cases tok with
    | name x =>
      obtain ⟨i,hit,_⟩ := (h.sym.lookup_vector h.tape.1.name.2).mp field
      rw [(NamedParse.resolve_iff h.sym.bank.1 x i).mp hit]
      exact ⟨i,g,ts,rfl⟩
    | lit => exact False.elim ((by decide : ¬2000000 ≤ 1) high)
    | sym k =>
      have hi : k ≤ 127 := h.tape.1.ok.2
      change 2000000 ≤ k at high
      omega
    | eol => exact False.elim (h.clean _ (.head _) rfl)

/-- The destination and assignment sign have already been read. Only
the second punctuation of a shift still has a gap constraint. -/
def Bad (ns vs : Names) (dst : Fin vs.length) (ts : MarkedRow) : Prop :=
  ∀ r : Rhs ns.length vs.length, erase ts = rhsTokens ns vs r →
    ((Action.assign dst r).shift = true → gap (ts.drop 2) = false) → False

def Denied (start : Cursor) (s : St) : Prop := ∃ t, Run start s B.halt t ∧ t.mem = s.mem

theorem Denied.before {a b : Cursor} (path : Run a s b t) (same : t.mem = s.mem)
    (stop : Denied b t) : Denied a s := by
  obtain ⟨u,run,keep⟩ := stop
  exact ⟨u,path.trans run,keep.trans same⟩

/-- The literal span guard belongs to both transfer directions. A bad
span can be caught even before the final LF check sees trailing junk. -/
theorem transfer_bad (bad : ¬ Guard s) : ∃ t, Run B.transfer s B.halt t ∧ t.mem = s.mem := by
  have one : s.regs R.p = s.regs R.start + 3 := Decidable.byContradiction fun no =>
    bad fun eq => False.elim (no eq)
  have lit : s.mem (s.regs R.start) = 1 := Decidable.byContradiction fun no =>
    bad fun _ eq => False.elim (no eq)
  let v := s.mem (s.regs R.start + 2)
  have invalid : literalOK v ≠ true := fun ok => bad fun _ _ => ok
  refine ⟨setReg s R.val v,?_,rfl⟩
  refine Run.no (decide_eq_false (not_not_intro one)) ?_
  refine Run.no (decide_eq_false (not_not_intro lit)) (Run.assign ?_)
  by_cases high : v > 16777212
  · exact Run.yes (l := .halt) (decide_eq_true high) Run.refl
  have low : ¬ v < 4093 := fun h => invalid (by rw [literalOK,ite_eq_right high,ite_eq_left h])
  have mid : v < 4608 := Nat.lt_of_not_ge fun h => invalid (by
    rw [literalOK,ite_eq_right high,ite_eq_right low,decide_eq_true h])
  exact Run.no (decide_eq_false high) (Run.no (decide_eq_false low)
    (Run.yes (l := .halt) (decide_eq_true mid) Run.refl))

private theorem junk (extra : s.mem (s.regs R.p) ≠ 10) :
    Run B.single s B.halt (setReg s R.link 1) :=
  (single s).trans (reserve_bad extra)

/-- Complement and binary operations use the same two home tests and
the same final LF test. Their register assignments in between differ. -/
theorem last_source (invert : Bool) (h : Input d ns vs s.mem (s.regs R.p+3) ts)
    (bad : ∀ (i : Fin vs.length) g, ts ≠ [(.name (vs.get i),g)]) :
    Denied (if invert then B.complement else B.vector_rhs) s := by
  let name := s.mem (s.regs R.p+3)
  by_cases low : name < 2000000
  · refine ⟨setReg s R.name name,?_,rfl⟩
    cases invert <;> exact Run.assign (Run.yes (l := .halt) (decide_eq_true low) Run.refl)
  by_cases scalar : s.mem (name+3) < 33
  · refine ⟨setReg s R.name name,?_,rfl⟩
    cases invert <;> exact Run.assign (Run.no (decide_eq_false low)
      (Run.yes (l := .halt) (decide_eq_true scalar) Run.refl))
  obtain ⟨i,g,us,rfl⟩ := h.vector_name (Nat.le_of_not_lt low) (Nat.le_of_not_lt scalar)
  have extra : s.mem (s.regs R.p+6) ≠ 10 := fun line => bad i g (by rw [h.tail.ended line])
  let u := setReg s R.name name
  let src := s.mem (name+3) - 33
  cases invert with
  | false =>
    let v := setReg (setReg u R.item src) R.p (s.regs R.p+6)
    refine ⟨setReg v R.link 1,?_,rfl⟩
    refine Run.assign (Run.no (decide_eq_false low) (Run.no (decide_eq_false scalar) ?_))
    exact Run.assign (Run.assign (Run.jump (l := .single) (junk extra)))
  | true =>
    let v := setReg (setReg u R.left src) R.p (s.regs R.p+6)
    let w := setReg (setReg v R.op 18) R.item 0
    refine ⟨setReg w R.link 1,?_,rfl⟩
    refine Run.assign (Run.no (decide_eq_false low) (Run.no (decide_eq_false scalar) ?_))
    iterate 4 refine Run.assign ?_
    exact Run.jump (l := .single) (junk extra)

end FormLang.Stage2.RegisterGuest.MalformedVector
