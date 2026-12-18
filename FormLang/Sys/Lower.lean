import FormLang.Sys.BulkCopy
import FormLang.Design

/-!
# Lower bounds over all programs, and optimality of `Sys` bulk copy

* `eval_writes`: every run of every program (source or inline assembly) changes
  at most as many memory words as it performs stores: the changed words lie in
  a list of exactly `store`-many addresses.
* `copy_store_lb`: any program whatsoever that copies `n` words (on every input)
  performs at least `n` stores on some input of every size `n`.
* `bulkCopy_store_optimal`: the `Sys` bulk copy performs exactly `n` stores, so
  it is optimal in stores among all programs, including hand-written assembly,
  and (by `compile_correct`) on the machine.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Lower
open Isa Sys Examples

theorem stepI_writes (i : Instr) (pc : Int) (s : MSt) :
    ∃ W : List Nat, W.length = (stepI i pc s).2.2.get .store ∧
      ∀ j, (stepI i pc s).2.1.mem j ≠ s.mem j → j ∈ W := by
  cases i with
  | basic b =>
    cases b with
    | st ra rs =>
      refine ⟨[s.regs ra], rfl, fun j hj => ?_⟩
      simp only [stepI, execB, upd] at hj
      split at hj
      · simp [*]
      · exact absurd rfl hj
    | stw k ra rs =>
      refine ⟨[s.regs ra / 8], rfl, fun j hj => ?_⟩
      simp only [stepI, execB, upd] at hj
      split at hj
      · simp [*]
      · exact absurd rfl hj
    | _ => exact ⟨[], rfl, fun j hj => absurd rfl hj⟩
  | bz => exact ⟨[], rfl, fun j hj => absurd rfl hj⟩
  | jmp => exact ⟨[], rfl, fun j hj => absurd rfl hj⟩

theorem steps_writes {D : List Instr} {a b : Int} {s s' : MSt} {c : Cost Res}
    (h : Steps D a s b s' c) :
    ∃ W : List Nat, W.length = c.get .store ∧ ∀ j, s'.mem j ≠ s.mem j → j ∈ W := by
  induction h with
  | refl => exact ⟨[], rfl, fun j hj => absurd rfl hj⟩
  | @step pc s i pc' s1 c0 _ _ _ _ hs _ ih =>
    obtain ⟨W0, l0, h0⟩ := stepI_writes i pc s
    rw [hs] at l0 h0
    obtain ⟨W1, l1, h1⟩ := ih
    refine ⟨W0 ++ W1, by simp [l0, l1], fun j hj => ?_⟩
    by_cases e : s1.mem j = s.mem j
    · exact List.mem_append_right _ (h1 j (by rw [← e] at hj; exact hj))
    · exact List.mem_append_left _ (h0 j e)

/-- **Writes are bounded by stores**, for every program. -/
theorem eval_writes {s : Stmt} {st st' : MSt} {c : Cost Res} (h : Eval s st st' c) :
    ∃ W : List Nat, W.length = c.get .store ∧ ∀ j, st'.mem j ≠ st.mem j → j ∈ W :=
  let ⟨W, l, hw⟩ := steps_writes (compile_run h); ⟨W, l, hw⟩

/-- The bulk-copy specification (`dst = r0`, `src = r1`, `n = r2`). -/
def CopySpec (st st' : MSt) : Prop :=
  ∀ i, i < st.regs 2 → st'.mem (st.regs 0 + i) = st.mem (st.regs 1 + i)

/-- A hard input of size `n`: source all ones, destination all zeros. -/
def hard (n : Nat) : MSt where
  regs := fun r => if r = 0 then n else if r = 1 then 0 else if r = 2 then n else 0
  mem := fun j => if j < n then 1 else 0

/-- **Lower bound over all programs**: any program that copies correctly does
at least `n` stores on the size-`n` hard input. -/
theorem copy_store_lb {s : Stmt} (n : Nat) {st' : MSt} {c : Cost Res}
    (h : Eval s (hard n) st' c) (hs : CopySpec (hard n) st') : n ≤ c.get .store := by
  obtain ⟨W, l, hw⟩ := eval_writes h
  have sub : List.range' n n ⊆ W := by
    intro j hj
    rw [List.mem_range'_1] at hj
    apply hw
    have h2 : (hard n).regs 2 = n := by simp [hard]
    have := hs (j - n) (by rw [h2]; omega)
    have r0 : (hard n).regs 0 = n := by simp [hard]
    have r1 : (hard n).regs 1 = 0 := rfl
    rw [r0, r1, Nat.zero_add, show n + (j - n) = j by omega] at this
    rw [this]
    simp only [hard]
    rw [if_pos (by omega), if_neg (by omega)]
    decide
  have := List.Nodup.length_le_of_subset (List.nodup_range' (step := 1)) sub
  simpa [l] using this

/-- **Store-optimality of `Sys` bulk copy.** On every input whose source and
destination are disjoint it does exactly `n` stores, and no correct program of
any kind does fewer on the hard inputs. -/
theorem bulkCopy_store_optimal (n : Nat) :
    (bulkCost n).get .store = n ∧
    ∀ (s : Stmt) (st' : MSt) (c : Cost Res), Eval s (hard n) st' c → CopySpec (hard n) st' →
      (bulkCost n).get .store ≤ c.get .store := by
  have e : (bulkCost n).get .store = n := by rw [bulkCost_eq]; rfl
  exact ⟨e, fun s st' c h hs => by rw [e]; exact copy_store_lb n h hs⟩

end FormLang.Sys.Lower
