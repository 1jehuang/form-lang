import FormLang.Stage2.SimdGuestSafetyVector
import FormLang.Stage2.SimdGuestSafetyScalar
import FormLang.Stage2.SimdGuestRecordRun

/-! Every successful pass through `emit` consumes a source row, no matter
how many rows a vector validation already consumed. All exits, including
malformed records and halt checks, are covered by the same induction. -/
namespace FormLang.Stage2.SimdGuest.Safety

variable {s : St} {base : Nat}

private theorem posted (h : Active base s) : Loop (Record.emit s) := by
  have c := h.1.2.1
  have out := c.output
  refine ⟨h.1.1,⟨c.plan_le,c.rv_le,h.2.2,h.advance.1.2.1.remaining,
    Nat.succ_le_succ c.row_le,?_⟩,?_⟩
  · change s.regs R.out + 4 = 9000000 + 4 * (s.regs R.row + 1)
    omega
  · intro a ha
    have low : a < s.regs R.out := by unfold Field at ha; omega
    rw [Record.emit_below low]
    exact h.1.2.2 a ha

private theorem emits (go : ∀ {t}, Loop t → base < t.regs R.pc → Guard B.record t) :
    Emits base := by
  intro s h
  have out := h.1.2.1.output
  have row := h.1.2.1.row_le
  have pc := h.1.pc
  have src := h.1.src
  iterate 4 refine .store (by simd_bounds) ?_
  iterate 4 refine .assign (by simd_bounds) ?_
  exact .jump (l := .record) (go (posted h) (Nat.lt_succ_of_le h.2.1))

private theorem read (h : Loop s) (out : Emits (s.regs R.pc)) : Guard B.read s := by
  have src := h.src
  refine .skip ⟨trivial,trivial⟩ (.check (by simd_bounds) ?_)
  intro hit
  have a : Active (s.regs R.pc) s := ⟨h,Nat.le_refl _,Nat.le_of_not_lt (of_decide_eq_false hit)⟩
  iterate 4 refine .assign (by simd_bounds) ?_
  exact .branch (l := .vector) ⟨trivial,trivial⟩ (fun _ => vector a out) (fun _ => scalar a out)

theorem record {s : St} (h : Loop s) : Guard B.record s := by
  have pc := h.pc
  have row := h.2.1.row_le
  have rv := h.rv
  have table := h.1.table_hi
  have marked : Loop (Record.mark s) := h.put (.inl (by change 8900000 + s.regs R.pc < 8950000; omega))
  refine .store (by simd_bounds) (.skip (by simd_bounds)
    (.branch (l := .finish) ⟨trivial,trivial⟩ ?_ ?_))
  · exact fun _ => finish h.2.1.output (Nat.le_trans row pc) pc h.1.body_le h.1.stop_hi h.1.span
  · intro _
    apply read marked
    apply emits
    intro t next gt
    exact record next
termination_by 16384 - s.regs R.pc
decreasing_by
  change s.regs R.pc < t.regs R.pc at gt
  have := next.pc
  omega

end FormLang.Stage2.SimdGuest.Safety
