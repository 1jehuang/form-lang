import FormLang.Stage2.ImportsGuestDirectory

/-! The snapshot byte-count loop. Both guards, on all raw bytes and on
the current file, are discharged as each nonzero byte is consumed. -/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports SelfHost SelfHost.Stage1

/-- Branch on the cell after the source terminator. -/
def B.more : Cursor := B.next_file.drop 4

namespace Index

structure Counted (s t : St) (n : Nat) : Prop where
  p : t.regs R.p = s.regs R.p + n
  raw : t.regs R.raw = s.regs R.raw + n
  node : t.regs R.node = s.regs R.node
  heap : t.regs R.heap = s.regs R.heap
  root : t.regs R.root = s.regs R.root
  limit : t.regs R.limit = s.regs R.limit
  budget : t.regs R.budget = s.regs R.budget
  mem : t.mem = s.mem

variable {s : St} {src : Cells}

private def nextByte (s : St) (c : Nat) :=
  setReg (setReg (setReg s R.ch c) R.raw (s.regs R.raw + 1)) R.p (s.regs R.p + 1)

private theorem count {c : Nat} (ok : s.regs R.p < s.regs R.limit) (read : s.mem (s.regs R.p) = c)
    (byte : 1 ≤ c ∧ c ≤ 255) (budget : s.regs R.raw + 1 ≤ s.regs R.budget)
    (file : s.regs R.p < s.mem (s.regs R.node + 3) + 131072) :
    Run B.span s B.span (nextByte s c) := by
  subst c
  refine Run.no (decide_eq_false (Nat.not_le_of_gt ok)) (Run.assign ?_)
  refine Run.no (decide_eq_false (show s.mem (s.regs R.p) ≠ 0 by omega))
    (Run.no (decide_eq_false (Nat.not_lt_of_ge byte.2)) (Run.assign ?_))
  exact Run.no (decide_eq_false (Nat.not_lt_of_ge budget))
    (Run.no (decide_eq_false (Nat.not_le_of_gt file)) (Run.assign (Run.jump (l := .span) Run.refl)))

theorem span (input : At s.mem (s.regs R.p) (src ++ [0])) (bytes : Bytes src)
    (room : s.regs R.p + src.length < s.regs R.limit)
    (budget : s.regs R.raw + src.length ≤ s.regs R.budget)
    (file : s.regs R.p + src.length ≤ s.mem (s.regs R.node + 3) + 131072) :
    ∃ t, Run B.span s B.next_file t ∧ Counted s t src.length := by
  induction src generalizing s with
  | nil =>
    have zero := (At_cons.mp input).1
    refine ⟨_,Run.no (decide_eq_false (Nat.not_le_of_gt room)) (Run.assign
      (Run.yes (l := .next_file) (decide_eq_true zero) Run.refl)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨read,rest⟩ := At_cons.mp input
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bytes
    rw [List.length_cons] at room budget file
    have step := count (by omega) read head (by omega) (by omega)
    obtain ⟨t,run,done⟩ := ih (s := nextByte s c) rest tail
      (show s.regs R.p + 1 + cs.length < s.regs R.limit by omega)
      (show s.regs R.raw + 1 + cs.length ≤ s.regs R.budget by omega)
      (show s.regs R.p + 1 + cs.length ≤ s.mem (s.regs R.node + 3) + 131072 by omega)
    refine ⟨t,step.trans run,?_,?_,done.node,done.heap,done.root,done.limit,done.budget,done.mem⟩
    · rw [done.p,List.length_cons]; change s.regs R.p + 1 + _ = _; omega
    · rw [done.raw,List.length_cons]; change s.regs R.raw + 1 + _ = _; omega

structure Visited (s t : St) (n : Nat) : Prop where
  p : t.regs R.p = s.regs R.p + n + 1
  raw : t.regs R.raw = s.regs R.raw + n
  heap : t.regs R.heap = s.regs R.heap
  root : t.regs R.root = s.regs R.root
  limit : t.regs R.limit = s.regs R.limit
  budget : t.regs R.budget = s.regs R.budget
  mode : t.regs R.mode = 1
  mem : t.mem = s.mem

theorem visit (input : At s.mem (s.regs R.p) (src ++ [0])) (bytes : Bytes src)
    (room : s.regs R.p + src.length + 1 < s.regs R.limit)
    (budget : s.regs R.raw + src.length ≤ s.regs R.budget)
    (start : s.mem (s.regs R.node + 3) = s.regs R.p)
    (size : 0 < src.length ∧ src.length ≤ 131072) :
    ∃ t, Run B.span s B.more t ∧ Visited s t src.length := by
  obtain ⟨u,run,done⟩ := span input bytes (by omega) budget (by omega)
  have ne : u.regs R.p ≠ u.mem (u.regs R.node + 3) := by
    rw [done.p,done.mem,done.node,start]; omega
  have lt : u.regs R.p + 1 < u.regs R.limit := by rw [done.p,done.limit]; exact room
  let v := setReg (setReg u R.p (u.regs R.p + 1)) R.mode 1
  have tail : Run B.next_file u B.more v := Run.no (decide_eq_false ne) (Run.assign
    (Run.no (decide_eq_false (Nat.not_le_of_gt lt)) (Run.assign Run.refl)))
  exact ⟨v,run.trans tail,congrArg (· + 1) done.p,done.raw,done.heap,done.root,done.limit,
    done.budget,rfl,done.mem⟩

end Index
end FormLang.Stage2.ImportsGuest
