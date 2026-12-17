import FormLang.Stage2.RegisterGuestVectorDecode

/-!
# Register-only vector assignments

The LF lookahead distinguishes a move from a binary operation. The second
punctuation of a shift must have gap zero. All other gaps after the start
of the row are immaterial on these paths.
-/
namespace FormLang.Stage2.RegisterGuest.VectorExec
open NamedParse (Names)
open NamedVector (Action rhsTokens)
open NamedControl (MarkedRow erase gap)
open Simd (Bin)

variable {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}

private def first (s : St) (x c : Nat) : St :=
  let t := setReg s R.left x
  let t := setReg t R.p (s.regs R.p + 3)
  let t := setReg t R.ch c
  setReg (setReg t R.op 17) R.item 0

private theorem operator (sym : Symbols d ns vs s.mem) (x : Fin vs.length) {c : Nat}
    (name : s.regs R.name = d (vs.get x)) (ch : s.mem (s.regs R.p + 3) = c) :
    Run rhs s (if c = 10 then B.single else B.vector_binary) (first s x.val c) := by
  have lo : 2000000 ≤ s.regs R.name := by
    rw [name]; exact (sym.bounds _ (sym.present _ (.inr (List.get_mem vs x)))).1
  have field : s.mem (s.regs R.name + 3) = 33 + x.val := by rw [name,sym.vector]
  have id : s.mem (s.regs R.name + 3) - 33 = x.val := by omega
  refine (vector lo (by omega)).trans ?_
  rw [← id,← ch]
  iterate 5 refine Run.assign ?_
  split
  · rename_i eq; exact Run.yes (l := .single) (decide_eq_true eq) Run.refl
  · rename_i ne; exact Run.no (decide_eq_false ne) Run.refl

theorem move (sym : Symbols d ns vs s.mem) (dst x : Fin vs.length)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (spell : erase ts = rhsTokens ns vs (.mov x))
    (name : s.regs R.name = s.mem (s.regs R.p)) (target : s.regs R.target = dst.val) :
    Stages rhs s ts.length (Action.assign (n := ns.length) dst (.mov x)) := by
  obtain ⟨_,rfl⟩ := singleton spell
  have path := operator sym x (c := 10) (name.trans tape.1.code) tape.2.1.code
  refine ⟨_, path.trans (single _), .pure rfl rfl rfl rfl rfl, rfl, rfl, ?_⟩
  change [17,s.regs R.target,x.val,0] = [17,dst.val,x.val,0]
  rw [target]

private def complemented (s : St) (x : Nat) : St :=
  let t := setReg s R.name (s.mem (s.regs R.p + 3))
  let t := setReg t R.left x
  let t := setReg t R.p (s.regs R.p + 6)
  setReg (setReg t R.op 18) R.item 0

private theorem invert (sym : Symbols d ns vs s.mem) (x : Fin vs.length)
    (mark : s.regs R.name = 126) (src : s.mem (s.regs R.p + 3) = d (vs.get x)) :
    Run rhs s B.single (complemented s x.val) := by
  obtain ⟨lo,field⟩ := home sym x src
  have hi : 33 ≤ s.mem (s.mem (s.regs R.p + 3) + 3) := by omega
  have id : s.mem (s.mem (s.regs R.p + 3) + 3) - 33 = x.val := by omega
  rw [← id]
  refine Run.no (decide_eq_false (show s.regs R.name ≠ 91 by omega)) ?_
  refine Run.yes (l := .complement) (decide_eq_true mark) ?_
  refine Run.assign (Run.no (decide_eq_false (Nat.not_lt.mpr lo)) ?_)
  refine Run.no (decide_eq_false (Nat.not_lt.mpr hi)) ?_
  iterate 4 refine Run.assign ?_
  exact Run.jump (l := .single) Run.refl

theorem complement (sym : Symbols d ns vs s.mem) (dst x : Fin vs.length)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (spell : erase ts = rhsTokens ns vs (.complement x))
    (name : s.regs R.name = s.mem (s.regs R.p)) (target : s.regs R.target = dst.val) :
    Stages rhs s ts.length (Action.assign (n := ns.length) dst (.complement x)) := by
  obtain ⟨_,_,rfl,rest⟩ := uncons spell
  obtain ⟨_,rfl⟩ := singleton rest
  have path := invert sym x (name.trans tape.1.code) tape.2.1.code
  refine ⟨_, path.trans (single _), .pure rfl rfl rfl rfl rfl, rfl, rfl, ?_⟩
  change [18,s.regs R.target,x.val,0] = [18,dst.val,x.val,0]
  rw [target]

private def second (s : St) (y : Nat) : St :=
  let t := setReg s R.name (s.mem (s.regs R.p + 3))
  let t := setReg t R.item y
  let t := setReg t R.p (s.regs R.p + 6)
  setReg t R.link 1

private theorem finish (sym : Symbols d ns vs s.mem) (y : Fin vs.length)
    (src : s.mem (s.regs R.p + 3) = d (vs.get y)) : Run B.vector_rhs s B.reserve (second s y.val) := by
  obtain ⟨lo,field⟩ := home sym y src
  have hi : 33 ≤ s.mem (s.mem (s.regs R.p + 3) + 3) := by omega
  have id : s.mem (s.mem (s.regs R.p + 3) + 3) - 33 = y.val := by omega
  rw [← id]
  refine Run.assign (Run.no (decide_eq_false (Nat.not_lt.mpr lo)) ?_)
  refine Run.no (decide_eq_false (Nat.not_lt.mpr hi)) ?_
  exact Run.assign (Run.assign (Run.jump (l := .single) (single _)))

/-- `p` addresses the first punctuation byte at `vector_binary`. The
shift branch advances it once more before reading the second source. -/
theorem binary (sym : Symbols d ns vs s.mem) (dst x y : Fin vs.length) (f : Bin)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (spell : erase ts = rhsTokens ns vs (.bin f x y))
    (tight : doubled f = true → gap (ts.drop 2) = false)
    (name : s.regs R.name = s.mem (s.regs R.p)) (target : s.regs R.target = dst.val) :
    Stages rhs s ts.length (Action.assign (n := ns.length) dst (.bin f x y)) := by
  rw [rhsTokens,signs,List.cons_append] at spell
  obtain ⟨_,_,rfl,sign⟩ := uncons spell
  obtain ⟨_,_,rfl,rest⟩ := uncons sign
  have path := operator sym x (c := byte f) (name.trans tape.1.code) tape.2.1.code
  rw [ite_eq_right (nonlf f)] at path
  let decoded := setReg (first s x.val (byte f)) R.op (opcode f)
  have front := path.trans (decode f rfl)
  by_cases sh : doubled f = true
  · rw [ite_eq_left sh] at front rest
    obtain ⟨g,_,rfl,last⟩ := uncons rest
    obtain ⟨_,rfl⟩ := singleton last
    have : g = false := tight sh
    subst g
    have more := front.trans (shift tape.2.2.1.code tape.2.2.1.gap)
    have done := more.trans (finish (s := setReg decoded R.p (decoded.regs R.p + 3))
      sym y tape.2.2.2.1.code)
    refine ⟨_,done,.pure rfl rfl rfl rfl rfl,rfl,rfl,?_⟩
    rw [binary_record,← target]; rfl
  · rw [ite_eq_right sh] at front rest
    obtain ⟨_,rfl⟩ := singleton rest
    have done := front.trans (finish (s := decoded) sym y tape.2.2.1.code)
    refine ⟨_,done,.pure rfl rfl rfl rfl rfl,rfl,rfl,?_⟩
    rw [binary_record,← target]; rfl

end FormLang.Stage2.RegisterGuest.VectorExec
