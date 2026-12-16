import FormLang.Stage2.SimdGuestRecordMemory

/-! A scalar row copies no payload words. A vector row overwrites exactly
its own reservation. In both cases the untouched suffix still contains
the final ECALL and the marker range ends just before the next boundary. -/
namespace FormLang.Stage2.SimdGuest.Record
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost

variable {p : List Row} {raw : List Nat} {i : Nat} {s t : St} {m m' : Nat → Nat}

private theorem Memory.advance (h : Memory p raw i (oldPC p i + 1) i m)
    (input : Input p raw) (bound : i < p.length)
    (same : ∀ a, (a < bodyBase p + offset p i ∨ bodyBase p + offset p (i+1) ≤ a) →
      (a ≤ 8900000 + oldPC p i ∨ 8900000 + oldPC p (i+1) ≤ a) → m' a = m a)
    (written : Slice m' (bodyBase p) (patched p raw) (offset p i) (offset p (i+1)))
    (interior : Slice m' 8900000 (markers p) (oldPC p i + 1) (oldPC p (i+1))) :
    Memory p raw (i+1) (oldPC p (i+1)) i m' := by
  have limit : oldPC p (i+1) ≤ 16384 := Nat.le_trans (oldPC_le bound) input.reserve_le
  have before : oldPC p i < oldPC p (i+1) := oldPC_strict (Nat.lt_succ_self i) bound
  have fits := input.offset_le (i+1)
  have endAt : tableBase p raw = bodyBase p + raw.length := rfl
  have space := input.space
  have keep (a : Nat) (outside : a < bodyBase p + offset p i ∨ tableBase p raw ≤ a)
      (marker : a < 8900000 + (oldPC p i + 1) ∨ 8950000 ≤ a)
      (_out : a < 9000000 + 4 * i) := same a (by omega) (by omega)
  have prior := h.kept.frame input (Nat.le_of_lt bound) keep (by omega)
  refine ⟨⟨prior.plans, prior.isa, prior.entries, prior.tables, prior.status,
    prior.written.join written, prior.map.join interior, prior.pending⟩, ?_⟩
  intro k low high
  have inc := offset_succ (List.getElem?_eq_getElem bound)
  rw [same _ (.inr (by omega)) (.inl (by omega))]
  exact h.unread k (by omega) high

theorem Memory.scalar (h : Memory p raw i (oldPC p i + 1) i s.mem)
    (input : Input p raw) {ins : Isa.Instr} (src : p[i]? = some (Row.scalar ins))
    (same : t.mem = s.mem) : Memory p raw (i+1) (oldPC p (i+1)) i t.mem := by
  rw [same]
  refine h.advance input (List.getElem?_eq_some_iff.mp src).choose (fun _ _ _ => rfl) ?_ ?_
  · intro k low high
    have endAt := input.offset_le (i+1)
    have original := h.unread k low (by omega)
    have pos : k - offset p i < Backend.Rv64.rvLen ins := by
      rw [offset_succ src, Row.words] at high
      omega
    have slot := patched_scalar raw src pos
    rw [Nat.add_sub_of_le low] at slot
    exact slot.trans original
  · rw [oldPC_succ src]
    exact .empty

theorem Memory.vector (h : Memory p raw i (oldPC p i + 1) i s.mem)
    (input : Input p raw) {v : Plan} (src : p[i]? = some (Row.vector v))
    (atRow : Dispatch p raw i s) (replace : Replaced v s t) :
    Memory p raw (i+1) (oldPC p (i+1)) i t.mem := by
  have off : offset p (i+1) = offset p i + v.width := by
    rw [offset_succ src, Row.words, Plan.patch_length]
  have pc : oldPC p (i+1) = oldPC p i + v.width := by
    rw [oldPC_succ src, Row.old, List.length_replicate]
  refine h.advance input (List.getElem?_eq_some_iff.mp src).choose ?_ ?_ ?_
  · intro a body map
    apply replace.same
    · rw [atRow.rv]; omega
    · rw [atRow.pc]; omega
  · intro k low high
    have pos : k - offset p i < v.width := by omega
    have slot := (input.scalar.vector src pos).2
    have write := Slice.of_at replace.patch (k - offset p i) (Nat.zero_le _)
      (by rw [v.patch_length]; exact pos)
    rw [Nat.add_sub_of_le low] at slot
    rw [atRow.rv, Nat.add_assoc, Nat.add_sub_of_le low] at write
    exact slot.trans write
  · intro k low high
    have pos : 0 < k - oldPC p i := by omega
    have lt : k - oldPC p i < v.width := by omega
    have slot := marker_interior src pos (by rw [Row.old, List.length_replicate]; exact lt)
    have zero := replace.zeros _ pos lt
    rw [Nat.add_sub_of_le (show oldPC p i ≤ k by omega)] at slot
    rw [atRow.pc, Nat.add_sub_of_le (show oldPC p i ≤ k by omega)] at zero
    rw [slot, zero]

/-- The extra map entry is the terminal boundary. The one remaining raw
word is also the sole remaining word of the patched payload. -/
theorem Memory.full (h : Memory p raw p.length (oldPC p p.length + 1) p.length m)
    (input : Input p raw) : At m 8900000 (markers p) ∧ At m 9000000 (pendingRows p).flatten ∧
      At m (bodyBase p) (patched p raw) := by
  refine ⟨?_, ?_, ?_⟩
  · have map := h.kept.map
    rw [oldPC_terminal, ← markers_length] at map
    exact map.full
  · have count : (pendingRows p).length = p.length := List.length_mapIdx
    have rows := h.kept.pending
    rw [List.take_of_length_le (Nat.le_of_eq count)] at rows
    exact rows
  · apply Slice.full
    apply h.kept.written.join
    intro k low high
    rw [input.scalar.size.2] at high
    have last : k = offset p p.length := by have := input.scalar.size.1; omega
    have eq := h.unread k low high
    rw [last, input.scalar.terminal.1] at eq
    rw [last, input.scalar.terminal.2, eq]

/-- Together with `Finished` this describes the final value of *every*
cell, including the arena beyond all three streams. Even the payload's
last word falls outside the region open to replacement. -/
def Framed (p : List Row) (raw : List Nat) (m m' : Nat → Nat) : Prop :=
  ∀ a, (a < bodyBase p ∨ tableBase p raw - 1 ≤ a) →
    (a < 8900000 ∨ 8900000 + (reserve p).length < a) →
    (a < 9000000 ∨ 9000000 + 4 * p.length ≤ a) → m' a = m a

theorem Framed.trans {m'' : Nat → Nat} (left : Framed p raw m m') (right : Framed p raw m' m'') :
    Framed p raw m m'' := fun a b k o => (right a b k o).trans (left a b k o)

theorem Framed.marker (pc : s.regs R.pc = oldPC p i) (bound : i ≤ p.length) :
    Framed p raw s.mem (mark s).mem := by
  intro a _ outside _
  have limit := oldPC_le bound
  simp only [mark, store, Stage1.upd_apply, pc,
    ite_eq_right (show a ≠ 8900000 + oldPC p i by omega)]

theorem Framed.output (out : s.regs R.out = 9000000 + 4 * i) (bound : i < p.length) :
    Framed p raw s.mem (emit s).mem := by
  intro a _ _ outside
  exact emit_frame (by omega)

theorem Framed.patch (input : Input p raw) {v : Plan} (src : p[i]? = some (.vector v))
    (atRow : Dispatch p raw i s) (replace : Replaced v s t) : Framed p raw s.mem t.mem := by
  intro a payload marker _
  apply replace.same
  · have fit := input.offset_le (i+1)
    rw [offset_succ src, Row.words, v.patch_length] at fit
    rw [atRow.rv]
    unfold tableBase at payload
    omega
  · have bound : oldPC p (i+1) ≤ (reserve p).length :=
      oldPC_le (List.getElem?_eq_some_iff.mp src).choose
    rw [oldPC_succ src, Row.old, List.length_replicate] at bound
    rw [atRow.pc]
    omega

end FormLang.Stage2.SimdGuest.Record
