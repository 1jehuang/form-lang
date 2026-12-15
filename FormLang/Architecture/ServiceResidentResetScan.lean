import FormLang.Architecture.ServiceResidentResetCode

/-! Readback at 0x11e771, starting at the reloaded R9. The CMP is a
translated qword read, not a check on a logical guest payload or on the
return registers of form_reset. The loop is projected in blocks of five
instructions (four on mismatch). No interleaving, faults, or fetch effects.
A mismatch branches to the controller epilogue, not to the answer check. -/
namespace FormLang.Architecture.ServiceResidentReset
open Backend.X64
open Dispatch.Low (Hit Stable touch)

abbrev address (i : Nat) := 0x11b900 + 8*i

def Clean (x : XSt) := ∀ i, i < 256 → x.m.mem (address i) = 0

def Readable (x : XSt) := ∀ i, i < 256 → Hit x.m (address i) false

/-- Last flags on the zero path are from CMP R9,256. The increment cannot
wrap on the domain of `Scan`. On a nonzero word CMP [..],0 leaves CF=ZF=0. -/
def advance (x : XSt) :=
  let n := x.r 9 + 1
  { (touch x (address (x.r 9))).set 9 n with cf := decide (n < 256), zf := decide (n = 256) }

def failure (x : XSt) :=
  { (touch x (address (x.r 9))).set 1 (x.r 14 % 2^32) with cf := false, zf := false }

/-- From CMP through the taken completion JE or the failure JMP. The
index is tested only *after* a successful read and increment. -/
inductive Scan : XSt → Nat → XSt → Nat → Prop where
  | mismatch {x : XSt} (lt : x.r 9 < 256) (hit : Hit x.m (address (x.r 9)) false)
      (nonzero : x.m.mem (address (x.r 9)) ≠ 0) : Scan x 0x11e450 (failure x) 4
  | last {x : XSt} (hit : Hit x.m (address (x.r 9)) false)
      (zero : x.m.mem (address (x.r 9)) = 0) (done : x.r 9 + 1 = 256) :
      Scan x 0x11ea01 (advance x) 5
  | more {x : XSt} {pc y n} (hit : Hit x.m (address (x.r 9)) false)
      (zero : x.m.mem (address (x.r 9)) = 0) (lt : x.r 9 + 1 < 256)
      (tail : Scan (advance x) pc y n) : Scan x pc y (n+5)

variable {x y z : XSt} {pc n : Nat}

private theorem index (x : XSt) : (advance x).r 9 = x.r 9+1 := rfl

private theorem advance_reg (x : XSt) (r : Nat) (ne : r ≠ 9) : (advance x).r r = x.r r :=
  ite_eq_right ne

private theorem stable (x : XSt) : Stable x (advance x) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- No supplied termination, success or path witness. -/
theorem Scan.total (hot : Readable x) (lt : x.r 9 < 256) : ∃ pc y n, Scan x pc y n := by
  generalize eq : 256 - x.r 9 = left
  induction left generalizing x with
  | zero => omega
  | succ k ih =>
    have hit := hot _ lt
    by_cases clear : x.m.mem (address (x.r 9)) = 0
    · by_cases done : x.r 9 + 1 = 256
      · exact ⟨_,_,_,.last hit clear done⟩
      · have bound : x.r 9 + 1 < 256 := by omega
        obtain ⟨_,_,_,tail⟩ := ih (x := advance x) (fun i hi => (stable x).hit (hot i hi))
          bound (by rw [index]; omega)
        exact ⟨_,_,_,.more hit clear bound tail⟩
    · exact ⟨_,_,_,.mismatch lt hit clear⟩

theorem Scan.unique {pc' m} (a : Scan x pc y n) (b : Scan x pc' z m) :
    pc = pc' ∧ y = z ∧ n = m := by
  induction a generalizing pc' z m with
  | mismatch => cases b <;> first | exact ⟨rfl,rfl,rfl⟩ | contradiction
  | last => cases b <;> first | exact ⟨rfl,rfl,rfl⟩ | contradiction | omega
  | more _ _ _ _ ih =>
    cases b with
    | mismatch => contradiction
    | last => omega
    | more _ _ _ tail =>
      obtain ⟨rfl,rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl,rfl⟩

structure Scanned (x : XSt) (pc : Nat) (y : XSt) (n : Nat) : Prop where
  stable : Stable x y
  memory : y.m.mem = x.m.mem
  df : y.df = x.df
  regs : ∀ r, r ≠ 9 → r ≠ 1 → y.r r = x.r r
  progress : x.r 9 ≤ y.r 9
  checked : ∀ i, x.r 9 ≤ i → i < y.r 9 → x.m.mem (address i) = 0
  stop : (pc = 0x11ea01 ∧ y.r 9 = 256 ∧ y.r 1 = x.r 1 ∧ y.zf = true ∧
          n = 5*(256 - x.r 9)) ∨
    (pc = 0x11e450 ∧ y.r 9 < 256 ∧ y.r 1 = x.r 14 % 2^32 ∧ y.zf = false ∧
     x.m.mem (address (y.r 9)) ≠ 0 ∧ n = 5*(y.r 9 - x.r 9) + 4)

/-- First-mismatch index and exact block count. In particular a failure
at index 255 still skips the answer check. -/
theorem Scan.result (s : Scan x pc y n) : Scanned x pc y n := by
  induction s with
  | @mismatch x lt _ ne =>
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ h => ite_eq_right h,
      Nat.le_refl _,?_,.inr ⟨rfl,lt,rfl,rfl,ne,?_⟩⟩
    · intro i lo hi
      change i < x.r 9 at hi
      omega
    · change 4 = 5*(x.r 9 - x.r 9) + 4
      omega
  | @last x _ zero done =>
    refine ⟨stable x,rfl,rfl,fun r h _ => advance_reg x r h,by rw [index]; omega,?_,
      .inl ⟨rfl,done,rfl,decide_eq_true done,by omega⟩⟩
    intro i lo hi
    rw [index] at hi
    rwa [show i = x.r 9 by omega]
  | @more x pc y n _ zero lt _ ih =>
    have step := ih.progress
    rw [index] at step
    refine ⟨(stable x).trans ih.stable,ih.memory,ih.df,
      fun r h g => (ih.regs r h g).trans (advance_reg x r h),by omega,?_,?_⟩
    · intro i lo hi
      by_cases eq : i = x.r 9
      · rwa [eq]
      · exact ih.checked i (by rw [index]; omega) hi
    · rcases ih.stop with ⟨a,b,c,d,e⟩ | ⟨a,b,c,d,e,f⟩
      · rw [index] at e
        exact .inl ⟨a,b,c,d,by omega⟩
      · rw [index] at f
        exact .inr ⟨a,b,c,d,e,by omega⟩

theorem Scan.continue_iff (s : Scan x pc y n) (start : x.r 9 = 0) :
    pc = 0x11ea01 ↔ Clean x := by
  have r := s.result
  rcases r.stop with ⟨done,last,_⟩ | ⟨fail,lt,_,_,ne,_⟩
  · exact ⟨fun _ i hi => r.checked i (by omega) (by omega),fun _ => done⟩
  · exact ⟨fun _ => by omega, fun clear => False.elim (ne (clear _ lt))⟩

/-- Even if the readback memory is arbitrary, a single dirty word excludes
continuation. Neither the first failing index nor the controller status
register (low 32 bits of R14) is supplied by the proof's caller. -/
theorem Scan.failed (s : Scan x pc y n) (start : x.r 9 = 0) {i : Nat} (lt : i < 256)
    (bad : x.m.mem (address i) ≠ 0) :
    pc = 0x11e450 ∧ pc ≠ 0x11ea01 ∧ y.r 9 ≤ i ∧ y.r 1 = x.r 14 % 2^32 ∧
    x.m.mem (address (y.r 9)) ≠ 0 ∧ n = 5*y.r 9 + 4 := by
  have r := s.result
  have early : y.r 9 ≤ i := Nat.le_of_not_gt fun gt => bad (r.checked i (by omega) gt)
  rcases r.stop with ⟨_,_,_⟩ | ⟨fail,_,status,_,ne,cost⟩
  · omega
  · exact ⟨fail,by omega,early,status,ne,by omega⟩

/-- Thus the success path has compared every one of the 256 words. -/
theorem Scan.complete (s : Scan x pc y n) (start : x.r 9 = 0) (clean : Clean x) :
    pc = 0x11ea01 ∧ y.r 9 = 256 ∧ y.zf = true ∧ n = 1280 := by
  rcases s.result.stop with ⟨a,b,_,d,e⟩ | ⟨_,lt,_,_,ne,_⟩
  · exact ⟨a,b,d,by omega⟩
  · exact False.elim (ne (clean _ lt))

#print axioms Scan.total
#print axioms Scan.continue_iff
#print axioms Scan.failed

end FormLang.Architecture.ServiceResidentReset
