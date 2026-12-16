import FormLang.Stage2.TermInternerGuestLink
import FormLang.Stage2.TermGuestCuts

/-!
# `bucket`, `lookup`, `search`, and `next` on the ordinary interning path

An optional variable slot supplies the first pointer only when initialized
and nonzero. Each unsuccessful comparison consumes one unit at `next`.
Induction on that meter works even for an arbitrary cyclic chain. The
`Search` derivation, endpoint, exact budget, and frame all come from the
same branch tests, not from a supplied successful search.
-/
namespace FormLang.Stage2.TermGuest.Interner
open TermMemo (World Triple)
open TermHeap (bucketOf first read Search)

variable {s : St} {w : World}

def head (s : St) := setReg s R.p (bucketOf (inputs s))

private theorem ordinary_lookup (s : St) (op : s.regs R.op ≠ 9) :
    Run B.lookup s B.search (setReg s R.node (s.mem (s.regs R.p))) :=
  .no (decide_eq_false op) (.assign (.label .refl))

private theorem variable_head (s : St) (v : s.regs R.tag = 1) :
    bucketOf (inputs s) = 9900 + s.regs R.tag := by
  simp [inputs, bucketOf, TermCompact.bucket, v]

/-- Even a failed shortcut leaves `p` at the ordinary bucket address. -/
theorem bucket_search (loaded : Loaded s w) (op : s.regs R.op ≠ 9) :
    Run B.bucket s B.search (setReg (head s) R.node (first w (inputs s))) := by
  unfold first
  rw [← loaded.mem, ← loaded.slots]
  by_cases v : s.regs R.tag = 1
  · have nz : s.regs R.tag ≠ 0 := by omega
    unfold head
    rw [variable_head s v]
    change Run _ _ _ (setReg (setReg s R.p (9900+s.regs R.tag)) R.node
      (if s.regs R.tag = 1 ∧ s.regs R.a < s.regs R.slots ∧ s.mem (75000+s.regs R.a) ≠ 0
       then s.mem (75000+s.regs R.a) else s.mem (9900+s.regs R.tag)))
    refine .assign (.no (decide_eq_false nz) (.no (not_ne v) (.no (decide_eq_false op) ?_)))
    by_cases far : s.regs R.a ≥ s.regs R.slots
    · rw [ite_eq_right (fun h => Nat.not_lt_of_ge far h.2.1)]
      exact .yes (decide_eq_true far) (ordinary_lookup _ op)
    refine .no (decide_eq_false far) (.assign ?_)
    by_cases zero : s.mem (75000+s.regs R.a) = 0
    · rw [ite_eq_right (fun h => h.2.2 zero)]
      refine .no (not_ne zero) (.jump ?_)
      let u := setReg s R.p (9900+s.regs R.tag)
      have path := ordinary_lookup (setReg u R.node (s.mem (75000+s.regs R.a))) op
      rw [overwrite] at path
      exact path
    · rw [ite_eq_left ⟨v, Nat.lt_of_not_ge far, zero⟩]
      exact .yes (decide_eq_true zero) .refl
  · rw [ite_eq_right (fun h => v h.1)]
    exact (nonvariable s v).trans (ordinary_lookup _ op)

/-- Only the fuel and candidate registers change during a search. -/
def scan (s : St) (p fuel : Nat) := setReg (setReg s R.fuel fuel) R.node p

def destination (p : Nat) := if p = 0 then B.allocate else B.found

private theorem scan_start (s : St) (p : Nat) : scan s p (s.regs R.fuel) = setReg s R.node p := by
  have same : setReg s R.fuel (s.regs R.fuel) = s := by
    refine NamedScalar.State.ext ?_ rfl
    funext j
    by_cases h : j = R.fuel <;> simp [setReg, h]
  rw [scan, same]

private theorem scan_next (s : St) (p k : Nat) :
    Run B.next (scan s p (k+1)) B.search (scan s (s.mem (p+3)) k) := by
  refine .no (decide_eq_false (Nat.succ_ne_zero k)) (.assign (.assign (.jump ?_)))
  let u := setReg (setReg (scan s p (k+1)) R.fuel k) R.node (s.mem (p+3))
  have eq : u = scan s (s.mem (p+3)) k := by
    refine NamedScalar.State.ext ?_ rfl
    funext j
    by_cases hn : j = R.node
    · simp [u, scan, setReg, hn]
    · by_cases hf : j = R.fuel <;> simp [u, scan, setReg, hn, hf]
  change Run B.search u _ _
  rw [eq]; exact .refl

private theorem compare (s : St) (p f : Nat) (nz : p ≠ 0) :
    (Run B.search (scan s p f) B.found (scan s p f) ∧ read s.mem p = inputs s) ∨
    (Run B.search (scan s p f) B.next (scan s p f) ∧ read s.mem p ≠ inputs s) := by
  by_cases tag : s.mem p = s.regs R.tag
  · by_cases a : s.mem (p+1) = s.regs R.a
    · by_cases b : s.mem (p+2) = s.regs R.b
      · refine .inl ⟨.no (decide_eq_false nz) (.no (not_ne tag) (.no (not_ne a)
          (.yes (decide_eq_true b) .refl))), ?_⟩
        unfold TermHeap.read inputs
        rw [tag, a, b]
      · exact .inr ⟨.no (decide_eq_false nz) (.no (not_ne tag) (.no (not_ne a)
          (.no (decide_eq_false b) (.label .refl)))), fun eq => b (congrArg Triple.b eq)⟩
    · exact .inr ⟨.no (decide_eq_false nz) (.no (not_ne tag) (.yes (decide_eq_true a) .refl)),
        fun eq => a (congrArg Triple.a eq)⟩
  · exact .inr ⟨.no (decide_eq_false nz) (.yes (decide_eq_true tag) .refl),
      fun eq => tag (congrArg Triple.tag eq)⟩

/-- `search` can succeed at zero fuel, but `next` cannot. The unsuccessful
case ends at the actual `reject` cursor with the last mismatched node. -/
theorem search (s : St) (p f : Nat) :
    (∃ q, Run B.search (scan s p f) B.reject (scan s q 0) ∧
      q ≠ 0 ∧ read s.mem q ≠ inputs s) ∨
    ∃ r c k, Run B.search (scan s p f) (destination r) (scan s r k) ∧
      Search s.mem (inputs s) p r c ∧ k+c = f := by
  by_cases empty : p = 0
  · subst p
    exact .inr ⟨0, 0, f, .yes (decide_eq_true rfl) .refl, .endOfList, rfl⟩
  rcases compare s p f empty with ⟨path, eq⟩ | ⟨path, ne⟩
  · refine .inr ⟨p, 0, f, ?_, .matchRow empty eq, rfl⟩
    rw [destination, ite_eq_right empty]; exact path
  cases f with
  | zero => exact .inl ⟨p, path.trans (.yes (decide_eq_true rfl) .refl), empty, ne⟩
  | succ f =>
    have step := path.trans (scan_next s p f)
    rcases search s (s.mem (p+3)) f with ⟨q, reject, miss⟩ | ⟨r, c, k, run, tail, cost⟩
    · exact .inl ⟨q, step.trans reject, miss⟩
    · exact .inr ⟨r, c+1, k, step.trans run, .next empty ne tail, congrArg Nat.succ cost⟩
termination_by f

/-- The comparison trace starts at the actual initialized slot or bucket
load. A zero result is the `allocate` edge, not a candidate match. -/
theorem lookup (loaded : Loaded s w) (op : s.regs R.op ≠ 9) :
    (∃ q, Run B.bucket s B.reject (scan (head s) q 0) ∧
      q ≠ 0 ∧ read s.mem q ≠ inputs s) ∨
    ∃ r c k, Run B.bucket s (destination r) (scan (head s) r k) ∧
      Search w.mem (inputs s) (first w (inputs s)) r c ∧ k+c = s.regs R.fuel := by
  have start : Run B.bucket s B.search (scan (head s) (first w (inputs s)) (s.regs R.fuel)) := by
    rw [show s.regs R.fuel = (head s).regs R.fuel from rfl, scan_start]
    exact bucket_search loaded op
  rcases search (head s) (first w (inputs s)) (s.regs R.fuel) with
    ⟨q, reject, miss⟩ | ⟨r, c, k, run, trace, cost⟩
  · exact .inl ⟨q, start.trans reject, miss⟩
  · refine .inr ⟨r, c, k, start.trans run, ?_, cost⟩
    rw [← loaded.mem]; exact trace

end FormLang.Stage2.TermGuest.Interner
