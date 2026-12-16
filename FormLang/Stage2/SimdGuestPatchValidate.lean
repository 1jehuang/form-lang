import FormLang.Stage2.SimdGuestPatchWidth
import FormLang.Stage2.SimdGuestBounds
import FormLang.Stage2.SimdGuestRecordRun

/-!
# Slot 37: validation of the full vector reservation

At iteration `k`, the current scalar row and relocation entry are the
`k`-th fence, and *only* the interior markers 1 through `k` have been
cleared. The next boundary marker and the current head survive the loop.
-/
namespace FormLang.Stage2.SimdGuest.Patch
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1

variable {s : St} {p : List Row} {raw : List Nat} {i k : Nat} {v : Plan}

private def scan (s : St) (k : Nat) : St :=
  let t := setReg s R.src (s.regs R.src + 4*k)
  let t := setReg t R.pc (s.regs R.pc + k)
  let m := fun a =>
    if 8900000 + s.regs R.pc < a ∧ a ≤ 8900000 + s.regs R.pc + k then 0 else s.mem a
  { setReg t R.i k with mem := m }

def checked (s : St) : St :=
  setReg (scan s (s.regs R.width - 1)) R.i (s.regs R.width)

private theorem scan_start (s : St) : setReg s R.i 0 = scan s 0 := by
  apply NamedScalar.State.ext
  · funext r
    by_cases h : r = R.pc
    · subst r; rfl
    by_cases g : r = R.src
    · subst r; rfl
    simp [setReg, scan, h, g]
  · funext a
    simp only [setReg, scan, Nat.add_zero]
    rw [ite_eq_right (by omega)]

private theorem scan_next (s : St) (k : Nat) :
    store (setReg (setReg (setReg (scan s k) R.i (k+1)) R.src (s.regs R.src + 4*k + 4))
      R.pc (s.regs R.pc + k + 1)) (8900000 + (s.regs R.pc + k + 1)) 0 = scan s (k+1) := by
  apply NamedScalar.State.ext
  · funext r
    by_cases hp : r = R.pc
    · subst r; rfl
    by_cases hs : r = R.src
    · subst r; simp [scan, store, setReg, R.i, R.pc, R.src, Nat.mul_succ, Nat.add_assoc]
    by_cases hi : r = R.i
    · subst r; rfl
    simp [scan, store, setReg, hp, hs, hi]
  · funext a
    simp only [scan, store, setReg, Isa.upd]
    repeat' first | rfl | split | omega

private theorem scan_read (s : St) (k : Nat) {a : Nat} (low : a < 8900000) :
    (scan s k).mem a = s.mem a := by
  simp only [scan]; rw [ite_eq_right (by omega)]

theorem checked_zero (s : St) {k : Nat} (lo : 0 < k) (hi : k < s.regs R.width) :
    (checked s).mem (8900000 + (s.regs R.pc + k)) = 0 := by
  simp only [checked, setReg, scan]; rw [ite_eq_left (by omega)]

theorem checked_same (s : St) {a : Nat} (outside : a ≤ 8900000 + s.regs R.pc ∨
    8900000 + s.regs R.pc + s.regs R.width ≤ a) : (checked s).mem a = s.mem a := by
  simp only [checked, setReg, scan]; rw [ite_eq_right (by omega)]

private structure Slot (t : St) : Prop where
  room : t.regs R.src + 4 ≤ t.regs R.body
  isa : At t.mem (t.regs R.src) [5, 0, 0, 0]
  entry : t.mem (t.regs R.table + t.regs R.pc) =
    5248000 + t.regs R.rv + t.regs R.i - t.regs R.body
  word : t.mem (t.regs R.rv + t.regs R.i) = 301990003

private theorem loop (slots : ∀ k < s.regs R.width, Slot (scan s k)) (k : Nat)
    (hk : k < s.regs R.width) : Run B.validate (scan s k) B.patch (checked s) := by
  obtain ⟨room, isa, entry, word⟩ := slots k hk
  simp only [At_cons] at isa
  obtain ⟨op, d, a, b, _⟩ := isa
  refine Run.no (decide_eq_false (Nat.not_lt_of_ge room)) ?_
  refine Run.no (ne_false op) (Run.no (ne_false d) (Run.no (ne_false a) (Run.no (ne_false b) ?_)))
  refine Run.no (ne_false entry) (Run.no (ne_false word) (Run.assign ?_))
  by_cases done : k + 1 = s.regs R.width
  · refine Run.yes (l := .patch) (decide_eq_true done) ?_
    change Run B.patch (setReg (scan s k) R.i (k+1)) B.patch (checked s)
    unfold checked; rw [← done, Nat.add_sub_cancel]; exact Run.refl
  refine Run.no (decide_eq_false done) ?_
  apply Run.assign; apply Run.assign; apply Run.store; apply Run.jump (l := .validate)
  exact (scan_next s k).symm ▸ loop slots (k+1) (by omega)
termination_by s.regs R.width - k

/-- The first code word following the span may be ECALL, but none of
this vector's stores may reach it or any part of the map. -/
theorem span_room (ok : Input p raw) (src : p[i]? = some (.vector v)) (f : Dispatch p raw i s) :
    s.regs R.rv + v.width ≤ s.regs R.end ∧ s.regs R.rv + v.width < 8900000 := by
  have hi := ok.offset_le (i+1)
  rw [offset_succ src, Row.words, v.patch_length] at hi
  have top := ok.space
  rw [tableBase] at top
  rw [f.rv, f.stop, tableBase]; omega

private theorem slot (ok : Input p raw) (src : p[i]? = some (.vector v))
    (f : Dispatch p raw i s) (op d a b : Nat) (hk : k < v.width) :
    Slot (scan (sized s op d a b v.width) k) := by
  have fence := reserve_fence src hk
  have inside := (List.getElem?_eq_some_iff.mp fence).choose
  have room : s.regs R.src + 4*k + 4 ≤ s.regs R.body := by
    rw [f.src, f.body, bodyBase, Isa.assemble_length]; omega
  have top := (ok.layout f.entries).2
  refine ⟨room, ?_, ?_, ?_⟩
  · change At (scan s k).mem (s.regs R.src + 4*k) [5, 0, 0, 0]
    have read : At s.mem (s.regs R.src + 4*k) [5, 0, 0, 0] := by
      rw [f.src, Nat.add_assoc, ← Nat.mul_add]
      exact Record.encoded f.isa fence
    apply At_frame read
    intro a _ high
    have top' : s.regs R.body < 8900000 := by rw [f.body]; rw [tableBase] at top; omega
    apply scan_read
    change a < s.regs R.src + 4*k + 4 at high
    omega
  · change (scan s k).mem (s.regs R.table + (s.regs R.pc + k)) =
      5248000 + s.regs R.rv + k - s.regs R.body
    rw [f.table, f.pc, f.rv, f.body, scan_read s k (by omega), ok.table_vector f.entries src hk]
    omega
  · change (scan s k).mem (s.regs R.rv + k) = 301990003
    have lt := (span_room ok src f).2
    rw [scan_read s k (by omega), f.rv]
    apply at_cell f.payload
    rw [List.getElem?_drop]; exact (ok.scalar.vector src hk).1

theorem validate (ok : Input p raw) (src : p[i]? = some (.vector v))
    (f : Dispatch p raw i s) (op d a b : Nat) :
    Run B.span (sized s op d a b v.width) B.patch (checked (sized s op d a b v.width)) := by
  refine Run.no (decide_eq_false (Nat.not_lt_of_ge (span_room ok src f).1)) ?_
  apply Run.assign; apply Run.label
  change Run B.validate (setReg (sized s op d a b v.width) R.i 0) _ _
  rw [scan_start]
  exact loop (fun _ hk => slot ok src f op d a b hk) 0 v.width_pos

/-- Setup tables are disjoint from the largest possible marker interval. -/
theorem checked_tables (ok : Input p raw) (src : p[i]? = some (.vector v))
    (f : Dispatch p raw i s) (op d a b : Nat) :
    Tables (checked (sized s op d a b v.width)).mem := by
  have next := oldPC_le (p := p) (i := i+1) (List.getElem?_eq_some_iff.mp src).choose
  rw [oldPC_succ src, Row.old, List.length_replicate] at next
  have cap := ok.reserve_le
  apply f.tables.frame
  intro x lo _
  apply checked_same (sized s op d a b v.width)
  right
  change 8900000 + s.regs R.pc + v.width ≤ x
  rw [f.pc]; omega

end FormLang.Stage2.SimdGuest.Patch
