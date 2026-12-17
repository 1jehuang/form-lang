import FormLang.Stage2.RegisterGuestVectorStage

/-!
# The transfer guard and the store-source lookahead

A span is checked during assembly only when the entire address is a
literal. This is not a proof of the dynamic transfer's RAM precondition.
-/
namespace FormLang.Stage2.RegisterGuest.VectorExec
open NamedParse (Names expression)
open NamedControl (MarkedRow erase)
open NamedScalar (Expr)
open NamedVector (literalOK checkAddress)

variable {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}

def Guard (s : St) : Prop :=
  s.regs R.p = s.regs R.start + 3 → s.mem (s.regs R.start) = 1 →
    literalOK (s.mem (s.regs R.start + 2)) = true

/-- The guest's two tests imply that the original *entire* operand is
one literal. Names carry high tags and punctuation has a non-control tag. -/
theorem guard (e : Expr ns.length true) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.start) ts) (spell : erase ts = expression ns e)
    (pos : s.regs R.p = s.regs R.start + 3*ts.length) (ok : checkAddress e = true) : Guard s := by
  intro one hit
  have len : ts.length = 1 := by omega
  obtain ⟨⟨tok,g⟩,rfl⟩ := List.length_eq_one_iff.mp len
  have code := tape.1.code.symm.trans hit
  have good := tape.1.ok
  cases tok with
  | lit v =>
    rw [tape.1.data v rfl]
    exact (NamedVector.literalOK_iff v).mpr ((NamedVector.checkAddress_iff ns e).mp ok v spell.symm)
  | name x =>
    have := (sym.bounds x good).1
    change d x = 1 at code
    omega
  | sym c =>
    change 32 < c ∧ c ≤ 127 at good
    change c = 1 at code
    omega
  | eol => exact False.elim ((by decide : (10 : Nat) ≠ 1) code)

private theorem literal_range {v : Nat} (ok : literalOK v = true) :
    v ≤ 16777212 ∧ (v < 4093 ∨ 4608 ≤ v) := by
  unfold literalOK at ok
  split at ok
  · contradiction
  split at ok <;> simp at ok <;> omega

private theorem checked (ok : Guard s) : ∃ v, Run B.transfer s B.checked (setReg s R.val v) := by
  by_cases one : s.regs R.p = s.regs R.start + 3
  · by_cases lit : s.mem (s.regs R.start) = 1
    · refine ⟨s.mem (s.regs R.start + 2), Run.no (decide_eq_false (not_not_intro one)) ?_⟩
      obtain ⟨hi,span⟩ := literal_range (ok one lit)
      refine Run.no (decide_eq_false (not_not_intro lit)) (Run.assign ?_)
      refine Run.no (decide_eq_false (Nat.not_lt.mpr hi)) ?_
      rcases span with lo | far
      · exact Run.yes (l := .checked) (decide_eq_true lo) Run.refl
      · have lo : 4093 ≤ s.mem (s.regs R.start + 2) := by omega
        exact Run.no (decide_eq_false (Nat.not_lt.mpr lo))
          (Run.no (decide_eq_false (Nat.not_lt.mpr far)) (Run.label Run.refl))
    · refine ⟨s.regs R.val, Run.no (decide_eq_false (not_not_intro one)) ?_⟩
      rw [reg_self]
      exact Run.yes (l := .checked) (decide_eq_true lit) Run.refl
  · refine ⟨s.regs R.val, ?_⟩
    rw [reg_self]
    exact Run.yes (l := .checked) (decide_eq_true one) Run.refl

/-- `checked` skips just `]` for a load, but also `= source` for a store. -/
def transferred (s : St) (load : Bool) (v : Nat) : St :=
  let t := setReg s R.val v
  let t := setReg t R.p (s.regs R.p + 3)
  let t := if load then t else setReg t R.p (s.regs R.p + 9)
  setReg (setReg t R.link 8) R.item 0

private theorem transfer (load : Bool) (ok : Guard s) (op : s.regs R.op = if load then 20 else 21) :
    ∃ v, Run B.transfer s B.reserve (transferred s load v) := by
  obtain ⟨v,path⟩ := checked ok
  refine ⟨v,path.trans (Run.assign ?_)⟩
  cases load
  · change s.regs R.op = 21 at op
    have ne : s.regs R.op ≠ 20 := by omega
    refine Run.no (decide_eq_false ne) (Run.assign (Run.label ?_))
    exact Run.assign (Run.assign (Run.label Run.refl))
  · refine Run.yes (l := .memory_op) (decide_eq_true op) ?_
    exact Run.assign (Run.assign (Run.label Run.refl))

theorem load_end (close : s.mem (s.regs R.p) = 93) (ok : Guard s) :
    ∃ v, Run B.vector_load s B.reserve (transferred (setReg s R.op 20) true v) := by
  obtain ⟨v,run⟩ := transfer (s := setReg s R.op 20) true ok rfl
  exact ⟨v,Run.no (decide_eq_false (not_not_intro close))
    (Run.assign (Run.jump (l := .transfer) run))⟩

def storeSource (s : St) (src : Nat) : St :=
  let t := setReg s R.name (s.mem (s.regs R.p + 6))
  setReg (setReg t R.target src) R.op 21

/-- The address expression is complete. Scalar and vector stores have run
identical code up to here. Only the source's physical home chooses the edge. -/
theorem store_end (sym : Symbols d ns vs s.mem) (src : Fin vs.length)
    (close : s.mem (s.regs R.p) = 93) (eq : s.mem (s.regs R.p + 3) = 61)
    (name : s.mem (s.regs R.p + 6) = d (vs.get src)) (ok : Guard s) :
    ∃ v, Run B.address s B.reserve (transferred (storeSource s src.val) false v) := by
  obtain ⟨lo,field⟩ := home sym src name
  have hi : 33 ≤ s.mem (s.mem (s.regs R.p + 6) + 3) := by omega
  have id : s.mem (s.mem (s.regs R.p + 6) + 3) - 33 = src.val := by omega
  rw [← id]
  obtain ⟨v,run⟩ := transfer (s := storeSource s (s.mem (s.mem (s.regs R.p + 6) + 3) - 33))
    false ok rfl
  refine ⟨v,Run.no (decide_eq_false (not_not_intro close)) ?_⟩
  refine Run.no (decide_eq_false (not_not_intro eq)) (Run.assign ?_)
  refine Run.no (decide_eq_false (Nat.not_lt.mpr lo)) ?_
  exact Run.yes (l := .vector_store) (decide_eq_true hi) (Run.assign (Run.assign (Run.label run)))

end FormLang.Stage2.RegisterGuest.VectorExec
