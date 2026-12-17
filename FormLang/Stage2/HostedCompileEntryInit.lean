import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.ProofInboxRead

/-! The ordinary compiler prologue, through both tests for sealed mode.
The two caller strings need not be adjacent or live at fixed addresses.
Only the clear at 8500000 can overlap a string in the file ABI window. -/
namespace FormLang.Stage2.HostedCompile.Entry
open HostPath (Memory Through)
open ProofInbox (Path Root suffix)

/-- The word following the bytes is their first NUL. Include it in the
address bound and the exclusion of the vector-plan clear. -/
structure Placed (m : Memory) (p : Nat) (xs : Path) : Prop where
  words : Through m p xs
  low : 100000 ≤ p
  high : p + xs.length < 10000000
  apart : p + xs.length < 8500000 ∨ 8500000 < p

/-- Driver inputs to an ordinary ELF build of a named `.form` root.
`audit` allows both root link policies. The literal indexed by the driver
at 1013 is a memory precondition, not an assumed comparison outcome. -/
structure Input (m : Memory) (path : Path) (r : Root) : Prop where
  kind : m 71 = 1
  audit : m 79 ≤ 1
  valid : r.Valid path
  root : Placed m (m 70) path
  literal : Placed m (m 1013) suffix

structure Flags (m : Memory) (diag : Nat) : Prop where
  output : m 72 = 2800000
  length : m 73 = 0
  width : m 74 = 8
  diagnostic : m 75 = diag
  isaWords : m 76 = 0
  sysLength : m 77 = 0
  plan : m 8500000 = 0
  errorStart : m 12010 = 0
  errorSize : m 12011 = 0
  capacity : m 12012 = 524288
  rootLength : m 12013 = 0
  payload : m 12014 = 0

private def outputs (m : Memory) : Memory :=
  let m := Isa.upd (Isa.upd (Isa.upd m 72 2800000) 73 0) 74 8
  Isa.upd (Isa.upd (Isa.upd m 75 21) 76 0) 77 0

private def clear (m : Memory) : Memory :=
  let m := Isa.upd (Isa.upd (Isa.upd m 8500000 0) 12010 0) 12011 0
  Isa.upd (Isa.upd m 12013 0) 12014 0

def initialMemory (m : Memory) : Memory := Isa.upd (clear (outputs m)) 12012 524288

private def args (s : St) : St :=
  let t := setReg (setReg s R.path (s.mem 70)) R.kind (s.mem 71)
  let t := setReg t R.base 17301504
  setReg (setReg t R.serial 17825792) R.image 18874368

def initial (s : St) : St :=
  serve (setReg (setReg (args s) R.budget 786432) R.bound 2497152) (initialMemory s.mem)

theorem flags (m : Memory) : Flags (initialMemory m) 21 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Outside (i : Nat) : Prop :=
  (i < 72 ∨ 77 < i) ∧ i ≠ 8500000 ∧ (i < 12010 ∨ 12014 < i)

theorem initial_frame (m : Memory) (i : Nat) (away : Outside i) : initialMemory m i = m i := by
  unfold Outside at away
  simp only [initialMemory, clear, outputs, Isa.upd]
  repeat rw [ite_eq_right (by omega)]

theorem Placed.keep {m a : Memory} {p : Nat} {xs : Path} (h : Placed m p xs)
    (frame : ∀ i, 100000 ≤ i → i ≠ 8500000 → a i = m i) : Through a p xs := by
  have low := h.low
  have apart := h.apart
  have same : HostPath.cells a p (xs.length + 1) = HostPath.cells m p (xs.length + 1) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    exact frame _ (by omega) (by omega)
  rw [HostPath.through_exact, same]
  exact HostPath.through_exact.mp h.words

theorem Placed.initial {m : Memory} {p : Nat} {xs : Path} (h : Placed m p xs) :
    Through (initialMemory m) p xs :=
  h.keep fun i lo off => initial_frame m i ⟨.inr (by omega),off,.inr (by omega)⟩

private theorem reset (s : St) : Run B.entry s B.arguments (serve s (clear (outputs s.mem))) [] := by
  iterate 11 refine Run.slot ?_
  exact Run.refl

private theorem address {p q : Code} {s t : St} {a b : Fin (2^64)} {r : Fin 23} {n : Nat}
    (sum : a.val + b.val = n) (small : n < 2^64)
    (tail : Run p (setReg s r n) q t []) :
    Run (.scalar (.assign r (.bin (.lit a) .add (.lit b))) :: p) s q t [] := by
  refine Run.assign ⟨trivial,trivial,show a.val + b.val < 2^64 by rw [sum]; exact small⟩ ?_
  change Run p (setReg s r (a.val + b.val)) q t []
  rw [sum]
  exact tail

private theorem arguments (s : St) : Run B.arguments s B.configure (args s) [] := by
  refine Run.assign ⟨trivial,show 70 < 33554432 by decide⟩ ?_
  refine Run.assign ⟨trivial,show 71 < 33554432 by decide⟩ ?_
  refine address (n := 17301504) (by decide) (by decide) ?_
  refine address (n := 17825792) (by decide) (by decide) ?_
  exact address (n := 18874368) (by decide) (by decide) Run.refl

/-- Neither initial registers nor old diagnostics, proof flags or plan contents
are preconditions. No path byte has been read at this cut. -/
theorem start (s : St) (kind : s.mem 71 = 1) : Run B.entry s B.root_path (initial s) [] := by
  have ordinary : s.mem 71 ≠ 5 := by omega
  refine (reset s).thenSilent ((arguments _).thenSilent ?_)
  refine Run.assign trivial (Run.assign trivial (Run.slot ?_))
  refine Run.yes (l := .setup) (decide_eq_true ordinary) trivial trivial ?_
  exact Run.yes (l := .root_path) (decide_eq_true ordinary) trivial trivial Run.refl

end FormLang.Stage2.HostedCompile.Entry
