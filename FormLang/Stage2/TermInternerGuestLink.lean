import FormLang.Stage2.TermGuestRun
import FormLang.Stage2.TermHeapStore

/-!
# The shared `bucket` and `link_node` blocks in `term.form`

The head calculation on composites and the actual stores at `link_node`
are shared between ordinary interning and the op 9 sweep. In particular a
sweep goes directly to `next_index`, without computing a new free index
or inspecting a variable slot. No invariant on the old heads is needed.
-/
namespace FormLang.Stage2.TermGuest
open TermMemo (addr Triple)
open TermCompact (bucket row install)
open TermHeap (bucketOf)

namespace Interner

variable {s : St} {i : Nat}

def inputs (s : St) : Triple := ⟨s.regs R.tag, s.regs R.a, s.regs R.b⟩

theorem not_ne {a b : Nat} (h : a = b) : decide (a ≠ b) = false :=
  decide_eq_false (fun ne => ne h)

theorem overwrite (s : St) (r : Fin 21) (a b : Nat) :
    setReg (setReg s r a) r b = setReg s r b := by
  refine NamedScalar.State.ext ?_ rfl
  funext j
  by_cases eq : j = r <;> simp [setReg, eq]

private def headAt (s : St) (p : Nat) :=
  if p ≥ 2750000 then p + 4 else p + 14010000 + s.regs R.tag

private theorem split_head (s : St) (p : Nat) :
    Run B.splitBucket (setReg s R.p p) B.lookup (setReg s R.p (headAt s p)) := by
  unfold headAt
  split
  · rename_i hi
    refine .yes (decide_eq_true hi) (.assign (.label ?_))
    change Run B.lookup (setReg (setReg s R.p p) R.p (p+4)) _ _
    rw [overwrite]; exact .refl
  · rename_i lo
    refine .no (decide_eq_false lo) (.assign (.jump ?_))
    change Run B.lookup (setReg (setReg s R.p p) R.p (p+14010000+s.regs R.tag)) _ _
    rw [overwrite]; exact .refl

private theorem composite_head (s : St) (p : Nat) :
    Run B.composite (setReg s R.p p) B.lookup
      (setReg s R.p (headAt s (if s.regs R.a ≥ s.regs R.b then s.regs R.a else s.regs R.b))) := by
  refine .assign ?_
  split
  · rename_i left
    refine .yes (decide_eq_true left) ?_
    change Run B.splitBucket (setReg (setReg s R.p p) R.p (s.regs R.a)) _ _
    rw [overwrite]; exact split_head _ _
  · rename_i right
    refine .no (decide_eq_false right) (.assign (.label ?_))
    change Run B.splitBucket (setReg (setReg (setReg s R.p p) R.p (s.regs R.a)) R.p
      (s.regs R.b)) _ _
    rw [overwrite, overwrite]; exact split_head _ _

/-- Only variables have a second, direct route to search or to relinking. -/
theorem nonvariable (s : St) (notVar : s.regs R.tag ≠ 1) :
    Run B.bucket s B.lookup (setReg s R.p (bucketOf (inputs s))) := by
  unfold bucketOf bucket inputs
  dsimp only
  by_cases h : s.regs R.tag = 0
  · rw [ite_eq_left h]
    exact .assign (.yes (decide_eq_true h) .refl)
  · rw [ite_eq_right h, ite_eq_right notVar]
    exact .assign (.no (decide_eq_false h) (.yes (decide_eq_true notVar)
      (composite_head s (9900+s.regs R.tag))))

/-- The link reads the head *before* the three unconditional stores.
The additional four clears occur precisely below the address split. -/
theorem link_node (node : s.regs R.node = addr i) :
    ∃ t : St, Run B.link_node s B.free_start t ∧
      t.mem = (install s.mem i (s.regs R.p) (s.regs R.slots)).1 ∧
      t.regs R.slots = (install s.mem i (s.regs R.p) (s.regs R.slots)).2 ∧
      ∀ r : Fin 21, r ≠ R.q → r ≠ R.slots → t.regs r = s.regs r := by
  let n := s.regs R.node
  let p := s.regs R.p
  let t := store (store (store s (n+3) (s.mem p)) (n+4) 0) p n
  by_cases hi : n ≥ 2750000
  · refine ⟨t, .store (.store (.store (.yes (decide_eq_true hi) .refl))), ?_, ?_,
      fun _ _ _ => rfl⟩
    all_goals unfold install; rw [← node]; dsimp only; rw [ite_eq_left hi]; rfl
  · let k := s.regs R.slots
    let q := n + 14010000
    let u := setReg (setReg (store t (75000+k) 0) R.slots (k+1)) R.q q
    let v := store (store (store u (q+2) 0) (q+3) 0) (q+4) 0
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · exact .store (.store (.store (.no (decide_eq_false hi)
        (.store (.assign (.assign (.store (.store (.store (.label .refl))))))))))
    · unfold install; rw [← node]; dsimp only; rw [ite_eq_right hi]; rfl
    · unfold install; rw [← node]; dsimp only; rw [ite_eq_right hi]; rfl
    · intro r hq hk
      change (if r = R.q then q else if r = R.slots then k+1 else s.regs r) = _
      rw [ite_eq_right hq, ite_eq_right hk]

private theorem bucket_sweep (s : St) (op : s.regs R.op = 9) :
    Run B.bucket s B.link_node (setReg s R.p (bucketOf (inputs s))) := by
  by_cases isVar : s.regs R.tag = 1
  · have nz : s.regs R.tag ≠ 0 := by omega
    unfold bucketOf bucket inputs
    dsimp only
    rw [ite_eq_right nz, ite_eq_left isVar]
    exact .assign (.no (decide_eq_false nz) (.no (not_ne isVar) (.yes (decide_eq_true op) .refl)))
  · exact (nonvariable s isVar).trans (.yes (decide_eq_true op) .refl)

end Interner

/-- One `op = 9` iteration, including the three row loads and the final
branch at `free_start`. This does not require any pre-initialised RAM. -/
theorem reindex_one {s : St} {i : Nat} (op : s.regs R.op = 9) (node : s.regs R.node = addr i) :
    ∃ t : St, Run B.reindex s B.next_index t ∧
      t.mem = (install s.mem i (bucket (row s.mem i)) (s.regs R.slots)).1 ∧
      t.regs R.slots = (install s.mem i (bucket (row s.mem i)) (s.regs R.slots)).2 ∧
      (∀ r : Fin 21, r ≠ R.tag → r ≠ R.a → r ≠ R.b → r ≠ R.p → r ≠ R.q →
        r ≠ R.slots → t.regs r = s.regs r) := by
  let n := s.regs R.node
  let u := setReg (setReg (setReg s R.tag (s.mem n)) R.a (s.mem (n+1))) R.b (s.mem (n+2))
  have start : Run B.reindex s B.bucket u := .assign (.assign (.assign (.jump .refl)))
  let v := setReg u R.p (bucketOf (Interner.inputs u))
  have head : Run B.bucket u B.link_node v := Interner.bucket_sweep u op
  obtain ⟨t, link, mem, slots, frame⟩ := Interner.link_node (s := v) (i := i) node
  have hop : t.regs R.op = 9 := (frame _ (by decide) (by decide)).trans op
  refine ⟨t, start.trans (head.trans (link.trans (.yes (decide_eq_true hop) .refl))),
    ?_, ?_, ?_⟩
  · unfold row; rw [← node]; exact mem
  · unfold row; rw [← node]; exact slots
  · intro r ht ha hb hp hq hk
    rw [frame r hq hk]
    simp only [v, u, setReg, ite_eq_right ht, ite_eq_right ha, ite_eq_right hb, ite_eq_right hp]

end FormLang.Stage2.TermGuest
