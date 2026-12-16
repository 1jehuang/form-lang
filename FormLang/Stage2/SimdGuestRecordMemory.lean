import FormLang.Stage2.SimdGuestRecordRun
import FormLang.Stage2.SimdGuestBounds

/-! Slot 37's live memory at a row boundary. Progress in the payload, the
marker map and the staging buffer is tracked separately. Writing a marker
does not consume a native word, and patching does not yet emit a row. -/
namespace FormLang.Stage2.SimdGuest.Record
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1

variable {m m' : Nat → Nat} {base lo mid hi : Nat} {xs : List Nat}
  {p : List Row} {raw : List Nat} {i pc j : Nat} {r : Row} {s : St}

/-- A half-open interval, indexed in the full stream rather than relative to
its moving start. This lets us join scalar and vector expansions uniformly. -/
def Slice (m : Nat → Nat) (base : Nat) (xs : List Nat) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → xs[k]? = some (m (base + k))

theorem Slice.empty : Slice m base xs lo lo := fun _ low high => False.elim (by omega)

theorem Slice.frame (h : Slice m base xs lo hi)
    (same : ∀ a, base + lo ≤ a → a < base + hi → m' a = m a) : Slice m' base xs lo hi := by
  intro k low high
  rw [same _ (by omega) (by omega), h k low high]

theorem Slice.join (left : Slice m base xs lo mid) (right : Slice m base xs mid hi) :
    Slice m base xs lo hi := by
  intro k low high
  rcases Nat.lt_or_ge k mid with less | ge
  · exact left k low less
  · exact right k ge high

theorem Slice.of_at (data : At m base xs) : Slice m base xs 0 xs.length := by
  intro k _ hk
  rw [List.getElem?_eq_getElem hk, data k hk]

theorem Slice.full (h : Slice m base xs 0 xs.length) : At m base xs := by
  intro k hk
  exact Option.some.inj ((h k (Nat.zero_le _) hk).symm.trans (List.getElem?_eq_getElem hk))

theorem Slice.tail (h : Slice m base xs lo xs.length) : At m (base + lo) (xs.drop lo) := by
  intro k hk
  have bound := hk
  rw [List.length_drop] at bound
  have slot := List.getElem?_eq_getElem hk
  rw [List.getElem?_drop, h _ (by omega) (by omega)] at slot
  rw [Nat.add_assoc]
  exact Option.some.inj slot

theorem pending_add (src : p[i]? = some r) :
    ((pendingRows p).take (i+1)).flatten =
      ((pendingRows p).take i).flatten ++ pendingRow (oldPC p i) r := by
  simp [pendingRows, List.take_add_one, List.getElem?_mapIdx, src]

theorem pending_length (bound : i ≤ p.length) :
    ((pendingRows p).take i).flatten.length = 4 * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have width (r : Row) : (pendingRow (oldPC p i) r).length = 4 := by
      cases r with
      | vector v => exact v.cells_length
      | scalar ins => cases ins <;> first | rfl | exact Isa.encode_length _
    rw [pending_add (List.getElem?_eq_getElem (show i < p.length from bound)),
      List.length_append, ih (by omega), width, Nat.mul_succ]

/-- Already consumed input, emitted prefixes and the immutable spans needed
on later visits. No assumptions on unused marker or output cells. -/
structure Kept (p : List Row) (raw : List Nat) (i pc j : Nat) (m : Nat → Nat) : Prop where
  plans : At m 8500003 (cells p)
  isa : At m (imageBase p) (Isa.assemble (reserve p))
  entries : At m (tableBase p raw) (nativeTable p)
  tables : Tables m
  status : m 524286 = 0
  written : Slice m (bodyBase p) (patched p raw) 0 (offset p i)
  map : Slice m 8900000 (markers p) 0 pc
  pending : At m 9000000 ((pendingRows p).take j).flatten

structure Memory (p : List Row) (raw : List Nat) (i pc j : Nat) (m : Nat → Nat) : Prop where
  kept : Kept p raw i pc j m
  unread : Slice m (bodyBase p) raw (offset p i) raw.length

/-- Common disjointness argument for each of the three write regions:
current patch, fresh markers and the new staging row. -/
theorem Kept.frame (h : Kept p raw i pc j m) (input : Input p raw) (rows : j ≤ p.length)
    (same : ∀ a, (a < bodyBase p + offset p i ∨ tableBase p raw ≤ a) →
      (a < 8900000 + pc ∨ 8950000 ≤ a) → a < 9000000 + 4 * j → m' a = m a)
    (small : pc ≤ 16385) : Kept p raw i pc j m' := by
  have space := input.space
  have fits := input.offset_le i
  have image : 8500003 + (cells p).length = imageBase p := rfl
  have body : imageBase p + (Isa.assemble (reserve p)).length = bodyBase p := rfl
  have table : bodyBase p + raw.length = tableBase p raw := rfl
  have before (a : Nat) (early : a < bodyBase p + offset p i) : m' a = m a :=
    same a (.inl early) (.inl (by omega)) (by omega)
  have after (a : Nat) (late : 8950000 ≤ a) (endAt : a < 9000000 + 4 * j) : m' a = m a :=
    same a (.inr (by omega)) (.inr late) endAt
  refine ⟨At_frame h.plans ?_, At_frame h.isa ?_, At_frame h.entries ?_, h.tables.frame ?_,
    ?_, h.written.frame ?_, h.map.frame ?_, At_frame h.pending ?_⟩
  · intro a _ high; exact before a (by omega)
  · intro a _ high; exact before a (by omega)
  · intro a low high; exact same a (.inr low) (.inl (by omega)) (by omega)
  · intro a low high; exact after a low (by omega)
  · rw [before _ (by omega), h.status]
  · intro a _ high; exact before a high
  · intro a low high; exact same a (.inr (by omega)) (.inl high) (by omega)
  · intro a low high
    rw [pending_length rows] at high
    exact after a (by omega) high

theorem Memory.start (h : Started p raw s) : Memory p raw 0 (oldPC p 0) 0 s.mem :=
  ⟨⟨h.plans, h.isa, h.entries, h.tables, h.status, .empty, .empty, At_nil _ _⟩, .of_at h.payload⟩

theorem Memory.marked (h : Memory p raw i (oldPC p i) i s.mem) (input : Input p raw)
    (bound : i ≤ p.length) (pc : s.regs R.pc = oldPC p i) (row : s.regs R.row = i) :
    Memory p raw i (oldPC p i + 1) i (mark s).mem := by
  have limit := Nat.le_trans (oldPC_le bound) input.reserve_le
  have space := input.space
  unfold tableBase at space
  have keep (a : Nat) (out : a < 8900000 + oldPC p i ∨ 8950000 ≤ a) :
      (mark s).mem a = s.mem a := by
    simp only [mark, store, upd_apply, pc, ite_eq_right (show a ≠ 8900000 + oldPC p i by omega)]
  have prior := h.kept.frame input bound (fun a _ addr _ => keep a addr) (by omega)
  refine ⟨⟨prior.plans, prior.isa, prior.entries, prior.tables, prior.status, prior.written,
    prior.map.join ?_, prior.pending⟩, h.unread.frame (fun a _ high => keep a (by omega))⟩
  intro k low high
  have eq : k = oldPC p i := by omega
  rw [eq, marker_boundary bound]
  simp [mark, store, pc, row]

theorem Memory.push (h : Memory p raw (i+1) (oldPC p (i+1)) i s.mem) (input : Input p raw)
    (src : p[i]? = some r) (out : s.regs R.out = 9000000 + 4 * i)
    (values : fields s = pendingRow (oldPC p i) r) :
    Memory p raw (i+1) (oldPC p (i+1)) (i+1) (emit s).mem := by
  have lt := (List.getElem?_eq_some_iff.mp src).choose
  have limit : oldPC p (i+1) ≤ 16384 := Nat.le_trans (oldPC_le lt) input.reserve_le
  have space := input.space
  unfold tableBase at space
  have prior := h.kept.frame input (Nat.le_of_lt lt)
    (fun a _ _ high => emit_below (s := s) (by omega)) (by omega)
  refine ⟨⟨prior.plans, prior.isa, prior.entries, prior.tables, prior.status, prior.written,
    prior.map, ?_⟩, h.unread.frame (fun a _ high => emit_below (by omega))⟩
  rw [pending_add src, At_append, pending_length (Nat.le_of_lt lt), ← out, ← values]
  exact ⟨prior.pending, emit_here s⟩

end FormLang.Stage2.SimdGuest.Record
