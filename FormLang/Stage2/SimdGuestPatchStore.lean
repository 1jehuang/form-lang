import FormLang.Stage2.SimdGuestPatchWidth

/-!
# Slot 37: stores into the scalar reservation

`put` is a left-to-right sequence of actual `Isa.upd` operations. Its
frame lemma is used during initialization: earlier native writes cannot
alias even the last group lookup in the `zero` loop.
-/
namespace FormLang.Stage2.SimdGuest.Patch
open Simd.Relocation SelfHost SelfHost.Stage1

variable {s : St} {v : Plan}

def put (m : Nat → Nat) (base : Nat) : List Nat → Nat → Nat
  | [] => m
  | x :: xs => put (Isa.upd m base x) (base + 1) xs

private theorem put_frame {m : Nat → Nat} {base a : Nat} {xs : List Nat}
    (outside : a < base ∨ base + xs.length ≤ a) : put m base xs a = m a := by
  induction xs generalizing m base with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at outside
    rw [put, ih (by omega), Isa.upd, ite_eq_right (by omega)]

private theorem put_at (m : Nat → Nat) (base : Nat) (xs : List Nat) :
    At (put m base xs) base xs := by
  induction xs generalizing m base with
  | nil => exact At_nil _ _
  | cons x xs ih =>
    rw [put, At_cons]
    exact ⟨(put_frame (Or.inl (Nat.lt_succ_self _))).trans (by simp [Isa.upd]), ih _ _⟩

private theorem put_snoc (m : Nat → Nat) (base : Nat) (xs : List Nat) (x : Nat) :
    put m base (xs ++ [x]) = Isa.upd (put m base xs) (base + xs.length) x := by
  induction xs generalizing m base with
  | nil => rfl
  | cons y xs ih =>
    rw [List.cons_append, put, ih, put, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- Only the scratch registers `i`, `val` and `addr` are assigned between
`patch` and `advance`. Keep the actual scratch values in the witness. -/
def dest (s : St) : St := setReg s R.val (s.mem (8950000 + s.regs R.d))

def address (s : St) : St := setReg (dest s) R.addr (s.mem (8950300 + s.regs R.a))

private def scratch (s : St) : Plan → St
  | .init n => setReg s R.i n
  | .load .. | .store .. => address s
  | _ => dest s

def written (s : St) (v : Plan) : St :=
  { scratch s v with mem := put s.mem (s.regs R.rv) v.patch }

theorem written_reg (s : St) (v : Plan) (r : Fin 22) (hi : r ≠ R.i) (hv : r ≠ R.val)
    (ha : r ≠ R.addr) : (written s v).regs r = s.regs r := by
  cases v <;> simp [written, scratch, address, dest, setReg, hi, hv, ha]

theorem written_at (s : St) (v : Plan) : At (written s v).mem (s.regs R.rv) v.patch :=
  put_at _ _ _

theorem written_same {a : Nat} (outside : a < s.regs R.rv ∨ s.regs R.rv + v.width ≤ a) :
    (written s v).mem a = s.mem a :=
  put_frame (by rw [v.patch_length]; exact outside)

private theorem zero_step (tab : Tables s.mem) {k : Nat} (index : k < 16)
    (room : s.regs R.rv + (10 + k) ≤ 8950000) :
    setReg (store (written s (.init k)) (s.regs R.rv + 10 + k)
      (1577070679 + (written s (.init k)).mem (8950000 + k))) R.i (k+1) =
      written s (.init (k+1)) := by
  have free : s.regs R.rv + (Plan.init k).width ≤ 8950000 + k := by
    rw [Plan.width]; omega
  rw [written_same (.inr free), tab.vd k index]
  apply NamedScalar.State.ext
  · have regs := congrArg NamedScalar.State.regs (set_twice s R.i k (k+1))
    exact regs
  · have words : (Plan.init (k+1)).patch = (Plan.init k).patch ++ [1577070679 + 256*k] := by
      simp [Plan.patch, List.range_succ]
    change Isa.upd (put s.mem (s.regs R.rv) (Plan.init k).patch) _ _ =
      put s.mem (s.regs R.rv) (Plan.init (k+1)).patch
    rw [words, put_snoc, Plan.patch_length, Plan.width, Nat.add_assoc]

private theorem zero_loop (tab : Tables s.mem) (cap : s.regs R.n ≤ 16)
    (room : s.regs R.rv + (10 + s.regs R.n) ≤ 8950000) (k : Nat) (hk : k < s.regs R.n) :
    Run B.zero (written s (.init k)) B.advance (written s (.init (s.regs R.n))) := by
  have step := zero_step tab (Nat.lt_of_lt_of_le hk cap) (by omega)
  apply Run.store; apply Run.assign
  by_cases more : k+1 < s.regs R.n
  · refine Run.yes (l := .zero) (decide_eq_true more) ?_
    exact step.symm ▸ zero_loop tab cap room (k+1) more
  refine Run.no (decide_eq_false more) ?_
  apply Run.jump (l := .advance)
  have done : k+1 = s.regs R.n := by omega
  have last : Run B.advance (written s (.init (k+1))) B.advance (written s (.init (s.regs R.n))) := by
    rw [done]; exact Run.refl
  exact step.symm ▸ last
termination_by s.regs R.n - k

/-- Ten fixed setup words, followed by one zeroing word per declared group. -/
theorem setup (tab : Tables s.mem) (op : s.regs R.op = 16)
    (lo : 0 < s.regs R.n) (cap : s.regs R.n ≤ 16)
    (room : s.regs R.rv + (10 + s.regs R.n) ≤ 8950000) :
    Run B.patch s B.advance (written s (.init (s.regs R.n))) := by
  refine Run.yes (l := .initialize) (decide_eq_true op) ?_
  iterate 10 apply Run.store
  apply Run.assign; apply Run.label
  exact zero_loop tab cap room 0 lo

end FormLang.Stage2.SimdGuest.Patch
