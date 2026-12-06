import FormLang.Surface
import FormLang.Tactics

namespace FormLang.SimdPairSum

/-- One event per input-load instruction. No instruction covers more than two words. -/
inductive Load where | one | pair

def words : List Load → Nat
  | [] => 0
  | .one :: ls => words ls + 1
  | .pair :: ls => words ls + 2

structure Run where
  value : UInt64
  loads : List Load

def scalar (a : UInt64) : List UInt64 → Run
  | [] => ⟨a, []⟩
  | x :: xs => let r := scalar (a+x) xs; ⟨r.value, .one :: r.loads⟩

def simd (a b : UInt64) : List UInt64 → Run
  | [] => ⟨a+b, []⟩
  | [x] => ⟨(a+b)+x, [.one]⟩
  | x :: y :: xs => let r := simd (a+x) (b+y) xs; ⟨r.value, .pair :: r.loads⟩

theorem scalar_exact (xs : List UInt64) (a : UInt64) :
    (scalar a xs).value = xs.foldl (·+·) a ∧ (words (scalar a xs).loads = xs.length) ∧
    (scalar a xs).loads.length = xs.length := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih => obtain ⟨v,w,l⟩ := ih (a+x); simp [scalar, words, v, w, l]

theorem simd_exact (xs : List UInt64) (a b : UInt64) :
    (simd a b xs).value = xs.foldl (·+·) (a+b) ∧ words (simd a b xs).loads = xs.length ∧
    (simd a b xs).loads.length = xs.length / 2 + xs.length % 2 := by
  fun_induction simd a b xs with
  | case1 => exact ⟨rfl,rfl,rfl⟩
  | case2 => exact ⟨rfl,rfl,by simp⟩
  | case3 a b x y xs r ih =>
    obtain ⟨v,w,l⟩ := ih
    have eq : (a+x)+(b+y) = ((a+b)+x)+y := by rw [← UInt64.add_assoc, UInt64.add_assoc a x b, UInt64.add_comm x b, ← UInt64.add_assoc]
    simp [r, words, v, w, l, eq] <;> omega

/-- Any trace covering all inputs needs at least this many load instructions. -/
theorem pack_lower (ls : List Load) (n : Nat) (covers : n ≤ words ls) :
    n / 2 + n % 2 ≤ ls.length := by
  have cap : words ls ≤ 2 * ls.length := by
    clear covers
    induction ls with
    | nil => decide
    | cons x ls ih => cases x <;> simp [words] <;> omega
  omega

theorem at512 (xs : List UInt64) (h : xs.length = 512) :
    (scalar 0 xs).loads.length = 512 ∧ (simd 0 0 xs).loads.length = 256 := by
  simp [(scalar_exact xs 0).2.2, (simd_exact xs 0 0).2.2, h]

/-- The Fn interface charges *words*, not events. Competitors compose either
    kernel with ordinary Prog control flow. The spec requires cursor progress,
    not just the numeric result. No target ISA or timing claim is made. -/
inductive Kernel where | scalarSum | pairSum

def Kernel.run : Kernel → List UInt64 → Run
  | .scalarSum => scalar 0
  | .pairSum => simd 0 0

theorem run_exact (k : Kernel) (xs : List UInt64) :
    (k.run xs).value = xs.foldl (·+·) 0 ∧ words (k.run xs).loads = xs.length := by
  cases k with
  | scalarSum => exact ⟨(scalar_exact xs 0).1, (scalar_exact xs 0).2.1⟩
  | pairSum => exact ⟨(simd_exact xs 0 0).1, (simd_exact xs 0 0).2.1⟩

structure State where
  pos : Nat
  rest : List UInt64
  value : UInt64

def step (k : Kernel) (s : State) : State × Cost Unit :=
  let r := k.run s.rest
  (⟨s.pos + words r.loads, [], r.value⟩, ⟨fun _ => words r.loads⟩)

def iface : Iface Unit := ⟨Kernel, State, step⟩
def spec (s t : State) := t = ⟨s.pos + s.rest.length, [], s.rest.foldl (·+·) 0⟩
def wordCost (s : State) : Cost Unit := ⟨fun _ => s.rest.length⟩

def certified (k : Kernel) : Fn iface .full where
  body := .op k
  spec := spec
  costFn := wordCost
  lowerBound := wordCost
  spec_ok s := by simp [spec, post, iface, exec, step, (run_exact k s.rest).1, (run_exact k s.rest).2]
  cost_exact s := by simp [cost, iface, exec, step, wordCost, (run_exact k s.rest).2]
  lb_valid Q h s _ := by
    have hp := potential_bound step State.pos () (fun _ _ => Nat.le_refl _) Q s
    change (post iface Q s).pos ≤ s.pos + (cost iface Q s).get () at hp
    rw [show post iface Q s = _ from h s] at hp
    exact Nat.le_of_add_le_add_left hp
  certificate := fun _ _ => rfl

end FormLang.SimdPairSum
