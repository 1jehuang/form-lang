import FormLang.Stage2.ModuleGuestSafeName

/-! A `use` may only copy a bounded interval from a previously published
node. Every successful iteration advances past its own semicolon. These
facts are independent of the correctness or even the syntax of the goal. -/
namespace FormLang.Stage2.ModuleGuest.Safety

structure Logic (r : Row) (m : Mem) (h name target split cut uses : Nat) : Prop where
  own : Node h name
  lt : target < split
  hi : split ≤ r.stop
  length : cut ≤ 9286433
  used : uses < 8192
  base : m 5005 ≤ 2097152

abbrev Work (r : Row) (s : St) := Logic r s.mem (s.regs R.heap) (s.regs R.name)
  (s.regs R.target) (s.regs R.split) (s.regs R.cut) (s.regs R.uses)

variable {r : Row} {m : Mem} {h name target split cut uses i j v q : Nat} {src s : St}

theorem Logic.resume (old : Work r src) (keep : Kept src s) : Work r s := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [keep.own]; exact old.own.grow keep.mono
  · rw [keep.left,keep.right]; exact old.lt
  · rw [keep.right]; exact old.hi
  · rw [keep.length]; exact old.length
  · rw [keep.used]; exact old.used
  · rw [keep.same _ (by unfold Outside; decide)]; exact old.base

theorem Logic.put (a : Logic r m h name target split cut uses) (lo : 1048576 ≤ i) :
    Logic r (Isa.upd m i v) h name target split cut uses := by
  refine { a with base := ?_ }
  rw [Isa.upd,ite_eq_right (by omega)]; exact a.base

theorem Logic.recut (a : Logic r m h name target split cut uses) (le : j ≤ 9286433) :
    Logic r m h name target split j uses := { a with length := le }

theorem Logic.inc (a : Logic r m h name target split cut uses) (lt : uses+1 < 8192) :
    Logic r m h name target split cut (uses+1) := { a with used := lt }

def More (r : Row) (q : Nat) := ∀ {s : St}, OK r (s.regs R.p) s → Work r s →
  q < s.regs R.p → s.regs R.p ≤ r.stop → Guard B.proof_space s

private theorem premise_end (ok : OK r (s.regs R.p) s) (work : Work r s)
    (lo : q ≤ s.regs R.p) (hi : s.regs R.p < r.stop)
    (room : s.regs R.out+5 ≤ 2097152) (tail : More r q) : Guard B.premise_end s := by
  have := r.cap
  have := work.used
  have := ok.out.1
  iterate 5 refine .store (by mod_bounds) ?_
  refine .assign (by mod_bounds) (.assign (by mod_bounds) (.branch ⟨trivial,trivial⟩
    (fun _ => .bounds) ?_))
  intro fits
  have can : s.regs R.uses+1 < 8192 := Nat.lt_of_not_ge (of_decide_eq_false fits)
  refine .assign (by mod_bounds) (.jump (tail ?_ ?_ (Nat.lt_succ_of_le lo) hi))
  · exact (((((ok.send (by omega)).send (by omega)).send (by omega)).send (by omega)).send
      (by omega)).mono (Nat.le_succ _)
  · exact (((((work.put ok.out.1).put (i := s.regs R.out+1) (by omega)).put
      (i := s.regs R.out+2) (by omega)).put (i := s.regs R.out+3) (by omega)).put
      (i := s.regs R.out+4) (by omega)).inc can

private theorem premise (ok : OK r (s.regs R.p) s) (work : Work r s)
    (lo : q ≤ s.regs R.p) (hi : s.regs R.p < r.stop) (pos : s.regs R.start < s.regs R.link)
    (cap : s.regs R.link ≤ 9286433)
    (room : s.regs R.out + (s.regs R.link-s.regs R.start) + 5 ≤ 2097152) (tail : More r q) :
    Guard B.premise s := by
  induction fuel : s.regs R.link - s.regs R.start using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds) ?_))
    refine .branch ⟨trivial,trivial⟩ ?_ ?_
    · intro more
      have cost : s.regs R.out+1 + (s.regs R.link-(s.regs R.start+1)) + 5 ≤ 2097152 := by omega
      exact ih (s.regs R.link - (s.regs R.start+1)) (by omega) (ok.send (by omega))
        (work.put ok.out.1) lo hi (of_decide_eq_true more) cap cost rfl
    · have cost : s.regs R.out+1+5 ≤ 2097152 := by omega
      exact fun _ => premise_end (ok.send (by omega)) (work.put ok.out.1) lo hi cost tail

private theorem expand (ok : OK r (s.regs R.p) s) (work : Work r s)
    (lo : q ≤ s.regs R.p) (hi : s.regs R.p < r.stop) (pos : s.regs R.start < s.regs R.link)
    (cap : s.regs R.link ≤ 9286433) (tail : More r q) : Guard (B.resolve.drop 3) s := by
  have := work.length
  have := ok.out
  refine .assign (by mod_bounds) (.branch ⟨trivial,trivial⟩ (fun _ => .bounds) ?_)
  intro len
  mod_test len
  refine .branch (by mod_bounds) (fun _ => .bounds) ?_
  intro fits
  mod_test fits
  have limit : s.regs R.cut + s.regs R.link - s.regs R.start ≤ 9286433 := by omega
  have room : s.regs R.out+1 + (s.regs R.link - s.regs R.start) + 5 ≤ 2097152 := by omega
  exact .store (by mod_bounds) (.assign (by mod_bounds) (.label (premise (ok.send (by omega))
    ((work.recut limit).put ok.out.1) lo hi pos cap room tail)))

private theorem resolve (ok : OK r (s.regs R.p) s) (work : Work r s)
    (lo : q ≤ s.regs R.p) (hi : s.regs R.p < r.stop)
    (node : Node (s.regs R.heap) (s.regs R.node)) (tail : More r q) : Guard B.resolve s := by
  have := ok.limit (Nat.le_of_lt hi)
  have := node.2.1
  refine .assign (by mod_bounds) (.branch ⟨trivial,trivial⟩ (fun _ => .bad_use) ?_)
  intro nz
  have nonzero : s.mem (s.regs R.node+4) ≠ 0 := of_decide_eq_false nz
  obtain ⟨pos,cap⟩ := (ok.forest.goals _ node).resolve_left nonzero
  exact .assign (by mod_bounds) (expand ok work lo hi pos cap tail)

theorem dependency (active : src.regs R.arg ≠ 0) (work : Work r src) (lo : q ≤ src.regs R.p)
    (tail : More r q) : Punctuation r src := by
  intro s found
  have arg : s.regs R.arg ≠ 0 := by rw [found.keep.arg]; exact active
  have hi := found.punct
  have := r.cap
  have := found.beginAt
  have := found.word
  have := found.endAt
  exact .yes ⟨trivial,trivial⟩ (decide_eq_true arg) (.either (by mod_bounds) .bad_use
    (resolve found.frame (work.resume found.keep) (by omega) hi found.node tail))

end FormLang.Stage2.ModuleGuest.Safety
