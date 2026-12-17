import FormLang.Stage2.SimdGuestSafetyFrame

/-! The vector patch writes at most 26 words. No patch can invalidate
its own field lookups. A lookup returns a u32 and even the four summands
of a binary instruction are therefore safe to add. -/
namespace FormLang.Stage2.SimdGuest.Safety
open NamedScalar (Expr)

/-- Only fields used by the selected encoding need to have small values. -/
def Kind (s : St) := s.regs R.op = 16 ∨
  (17 ≤ s.regs R.op ∧ s.regs R.op ≤ 29 ∧ s.regs R.d < 16 ∧ s.regs R.a < 27 ∧
    (s.regs R.op < 19 → s.regs R.a < 16) ∧
    (22 ≤ s.regs R.op → s.regs R.a < 16 ∧ s.regs R.b < 16))

def Work (base : Nat) (s : St) :=
  Active base s ∧ s.regs R.rv + s.regs R.width ≤ s.regs R.end

variable {base : Nat} {s : St} {q : Cursor} {addr e : Expr 22 true}

private theorem field {m} (h : Lookup m) (a : Fin (2^64)) (i : Nat) (hit : Field (a.val + i)) :
    m (a.val + i) < 2^32 := h _ hit

private theorem advance (h : Work base s) (out : Emits base) : Guard B.advance s := by
  have := h.1.1.1.stop_hi
  have := h.2
  exact .assign (by simd_bounds) (.label (out (h.1.move h.2)))

/-- Forget the overwritten data between successive stores. Keep exactly
the register facts needed by a particular store sequence. -/
private theorem write {P : (Fin 22 → Nat) → Prop} (h : Work base s) (held : P s.regs)
    (ok : s.regs R.rv ≤ 8900000 → Bounded addr s ∧ Bounded e s ∧ addr.eval s < 8950000)
    (tail : ∀ t, Work base t → P t.regs → Guard q t) : Guard (.scalar (.store addr e) :: q) s := by
  obtain ⟨a,b,low⟩ := ok h.1.1.rv
  exact .store ⟨a,b,Nat.lt_trans low (by decide)⟩ (tail _ ⟨h.1.put low,h.2⟩ held)

private theorem constant (h : Work base s)
    (ok : s.regs R.rv ≤ 8900000 → Bounded addr s ∧ Bounded e s ∧ addr.eval s < 8950000)
    (tail : ∀ t, Work base t → Guard q t) : Guard (.scalar (.store addr e) :: q) s :=
  write (P := fun _ => True) h trivial ok (fun t h _ => tail t h)

private theorem zero {s : St} (h : Work base s) (out : Emits base) (i : s.regs R.i < 16) :
    Guard B.zero s := by
  have vd := field h.1.1.2.2 8950000 (s.regs R.i) (.inl (by simd_bounds))
  have rv := h.1.1.rv
  have groups := h.1.1.1.groups
  have put : ∀ v, Work base (store s (s.regs R.rv + 10 + s.regs R.i) v) :=
    fun _ => ⟨h.1.put (by omega),h.2⟩
  refine .store (by simd_bounds) (.assign (by simd_bounds) (.branch (l := .zero) ⟨trivial,trivial⟩
    ?_ (fun _ => .jump (l := .advance) (advance (put _) out))))
  intro hit
  have more : s.regs R.i + 1 < s.regs R.n := of_decide_eq_true hit
  exact zero (put _) out (Nat.lt_of_lt_of_le more groups)
termination_by 16 - s.regs R.i
decreasing_by
  change 16 - (s.regs R.i + 1) < _
  omega

private theorem init (h : Work base s) (out : Emits base) : Guard B.initialize s := by
  iterate 10
    refine constant h (by intro rv; simd_bounds) ?_
    intro t h
  exact .assign trivial (.label (zero h out (show 0 < 16 by decide)))

private def Parts (regs : Fin 22 → Nat) := regs R.val < 2^32 ∧ regs R.addr < 2^32

private theorem transfer (h : Work base s) (out : Emits base) (a : s.regs R.a < 27)
    (val : s.regs R.val < 2^32) : Guard B.transfer s := by
  have before := h.1.1.rv
  have rs := field h.1.1.2.2 8950300 (s.regs R.a) (.inr (.inr (.inr (.inl (by simd_bounds)))))
  let t := setReg s R.addr (s.mem (8950300 + s.regs R.a))
  have parts : Parts t.regs := ⟨val,rs⟩
  refine .assign (by simd_bounds) ?_
  iterate 8
    refine write h parts (by intro rv; obtain ⟨v,d⟩ := parts; simd_bounds) ?_
    intro t h parts
  refine .branch (l := .advance) ⟨trivial,trivial⟩ (fun _ => advance h out) (fun _ => ?_)
  exact write h parts (by intro rv; obtain ⟨v,d⟩ := parts; simd_bounds)
    (fun _ h _ => .label (advance h out))

private theorem binary (h : Work base s) (out : Emits base) (val : s.regs R.val < 2^32)
    (lo : 22 ≤ s.regs R.op) (hi : s.regs R.op ≤ 29)
    (a : s.regs R.a < 16) (b : s.regs R.b < 16) : Guard B.binary_patch s := by
  have table := h.1.1.2.2
  have op := field table 8950400 (s.regs R.op) (.inr (.inr (.inr (.inr (by simd_bounds)))))
  have va := field table 8950100 (s.regs R.a) (.inr (.inl (by simd_bounds)))
  have vb := field table 8950200 (s.regs R.b) (.inr (.inr (.inl (by simd_bounds))))
  exact constant h (by intro rv; simd_bounds) (fun _ h => .jump (l := .advance) (advance h out))

theorem patch (h : Work base s) (out : Emits base) (kind : Kind s) : Guard B.patch s := by
  refine .branch (l := .initialize) ⟨trivial,trivial⟩ (fun _ => init h out) ?_
  intro miss
  have ne : s.regs R.op ≠ 16 := of_decide_eq_false miss
  obtain ⟨_,hi,d,a,unary,both⟩ := kind.resolve_left ne
  have table := h.1.1.2.2
  have before := h.1.1.rv
  have vd := field table 8950000 (s.regs R.d) (.inl (by simd_bounds))
  refine .assign (by simd_bounds) (.branch (l := .move) ⟨trivial,trivial⟩ ?_ (fun _ => ?_))
  · intro hit
    have op : s.regs R.op = 17 := of_decide_eq_true hit
    have small := unary (by omega)
    have vs := field table 8950200 (s.regs R.a) (.inr (.inr (.inl (by simd_bounds))))
    exact constant h (by intro rv; simd_bounds) (fun _ h => .jump (l := .advance) (advance h out))
  refine .branch (l := .complement) ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro hit
    have op : s.regs R.op = 18 := of_decide_eq_true hit
    have small := unary (by omega)
    have vs := field table 8950100 (s.regs R.a) (.inr (.inl (by simd_bounds)))
    exact constant h (by intro rv; simd_bounds) (fun _ h => .jump (l := .advance) (advance h out))
  refine .branch (l := .splat) ⟨trivial,trivial⟩ ?_ (fun _ => ?_)
  · intro _
    have rs := field table 8950300 (s.regs R.a) (.inr (.inr (.inr (.inl (by simd_bounds)))))
    exact constant h (by intro rv; simd_bounds) (fun _ h => .jump (l := .advance) (advance h out))
  refine .branch (l := .transfer) ⟨trivial,trivial⟩ (fun _ => transfer h out a vd) ?_
  intro other
  have lo : 22 ≤ s.regs R.op := Nat.le_of_not_lt (of_decide_eq_false other)
  exact binary h out vd lo hi (both lo).1 (both lo).2

end FormLang.Stage2.SimdGuest.Safety
