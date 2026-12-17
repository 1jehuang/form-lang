import FormLang.Stage2.SimdGuestFinishBranch
import FormLang.Stage2.SimdGuestPacket

/-!
# Slot 37: relocation and publication of the guest output

The first loop consumes the pending output *in place*. Its invariant only
uses the unread suffix. Its frame ensures the already relocated prefix,
the marker map and the patched input survive. The second loop appends the
native words, including the terminal ECALL, before publishing both lengths.
-/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation SelfHost SelfHost.Stage1

namespace FinishPass
variable {p : List Row} {rows : List (List Nat)} {raw : List Nat} {i : Nat} {s t : St}

private structure Walk (p : List Row) (i : Nat) (s : St) : Prop where
  index : s.regs R.i = i
  place : s.regs R.j = 9000000 + 4 * i
  out : s.regs R.out = 9000000 + 4 * p.length
  pc : s.regs R.pc = (reserve p).length
  map : At s.mem 8900000 (markers p)
  pending : At s.mem (s.regs R.j) ((pendingRows p).drop i).flatten

private structure Relocated (s t : St) (xs : List Nat) : Prop where
  data : At t.mem (s.regs R.j) xs
  frame : ∀ a, a < s.regs R.j → t.mem a = s.mem a
  body : t.regs R.body = s.regs R.body
  stop : t.regs R.end = s.regs R.end
  out : t.regs R.out = s.regs R.out

private theorem uncons {ys : List (List Nat)} {xs : List Nat} (atRow : ys[i]? = some xs) :
    (ys.drop i).flatten = xs ++ (ys.drop (i+1)).flatten := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atRow
  rw [List.drop_eq_getElem_cons lt, eq, List.flatten_cons]

private theorem unread {r : Row} (w : Walk p i s) (src : p[i]? = some r) :
    At s.mem (s.regs R.j) (pendingRow (oldPC p i) r) ∧
    At s.mem (s.regs R.j + 4) ((pendingRows p).drop (i+1)).flatten := by
  have slot : (pendingRows p)[i]? = some (pendingRow (oldPC p i) r) := by
    rw [pendingRows, List.getElem?_mapIdx, src]; rfl
  have width : (pendingRow (oldPC p i) r).length = 4 := by
    cases r with
    | vector v => exact v.cells_length
    | scalar ins => cases ins <;> first | rfl | exact Isa.encode_length _
  have mem := w.pending
  rw [uncons slot, At_append, width] at mem
  exact mem

private def advance (t : St) : St :=
  setReg (setReg t R.i (t.regs R.i + 1)) R.j (t.regs R.j + 4)

private theorem advance_run (t : St) : Run B.next t B.branch (advance t) := by
  apply Run.assign
  apply Run.assign
  exact Run.jump (l := .branch) .refl

private theorem advance_walk {xs : List Nat} (bound : (reserve p).length ≤ 16384)
    (w : Walk p i s) (e : Effect s t xs)
    (tail : At s.mem (s.regs R.j + 4) ((pendingRows p).drop (i+1)).flatten) :
    Walk p (i+1) (advance t) := by
  have step : (advance t).regs R.j = s.regs R.j + 4 :=
    congrArg (· + 4) (e.regs R.j (by decide))
  refine ⟨congrArg (· + 1) ((e.regs R.i (by decide)).trans w.index), ?_,
    (e.regs R.out (by decide)).trans w.out, (e.regs R.pc (by decide)).trans w.pc, ?_, ?_⟩
  · rw [step, w.place]; omega
  · refine At_frame w.map fun a _ hi => e.frame a (.inl ?_)
    rw [markers_length] at hi
    rw [w.place]; omega
  · rw [step]
    exact At_frame tail fun a lo _ => e.frame a (.inr lo)

/-- The pending and reference suffixes are taken at the same *row* index.
The old-PC arithmetic happens only inside the selected `compactRow`. -/
private theorem relocateLoop (bound : (reserve p).length ≤ 16384)
    (hit : compact p = some rows) (n : Nat) (left : i + n = p.length) (w : Walk p i s) :
    ∃ t, Run B.branch s B.payload t ∧ Relocated s t (rows.drop i).flatten := by
  induction n generalizing i s with
  | zero =>
    have eq : s.regs R.j = s.regs R.out := by rw [w.place, w.out]; omega
    have last : i = rows.length := by rw [(compact_size hit).1]; exact left
    rw [last, List.drop_length, List.flatten_nil]
    exact ⟨s, Run.yes (l := .payload) (decide_eq_true eq) .refl,
      At_nil _ _, fun _ _ => rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have src := List.getElem?_eq_getElem (show i < p.length by omega)
    obtain ⟨xs, slot, row⟩ := compact_at hit src
    obtain ⟨mem, tail⟩ := unread w src
    have active : s.regs R.j ≠ s.regs R.out := by rw [w.place, w.out]; omega
    obtain ⟨t, path, e⟩ := branch ⟨active, w.index, w.pc, w.map⟩ mem row
    obtain ⟨u, more, done⟩ := ih (i := i+1) (by omega) (advance_walk bound w e tail)
    have step : (advance t).regs R.j = s.regs R.j + 4 :=
      congrArg (· + 4) (e.regs R.j (by decide))
    have width := compact_width hit xs (List.mem_iff_getElem?.mpr ⟨i, slot⟩)
    rw [uncons slot]
    refine ⟨u, path.trans ((advance_run t).trans more), ?_, ?_,
      done.body.trans (e.regs R.body (by decide)), done.stop.trans (e.regs R.end (by decide)),
      done.out.trans (e.regs R.out (by decide))⟩
    · rw [At_append, width, ← step]
      refine ⟨At_frame e.row fun a _ hi => done.frame a ?_, done.data⟩
      rw [step, ← width]; exact hi
    · intro a lo
      exact (done.frame a (by rw [step]; omega)).trans (e.frame a (.inl lo))

private structure Payload (rows : List (List Nat)) (code : List Nat) (s : St) : Prop where
  rowsAt : At s.mem 9000000 rows.flatten
  out : s.regs R.out = 9000000 + rows.flatten.length
  data : At s.mem (s.regs R.body) code
  stop : s.regs R.end + 1 = s.regs R.body + code.length
  disjoint : s.regs R.end < s.regs R.out
  status : s.mem 524286 = 0

private theorem relocate (ok : Input p raw) (hit : compact p = some rows)
    (h : Finished p raw s) :
    ∃ t, Run B.finish s B.payload t ∧ LowFrame s.mem t.mem ∧ Payload rows (patched p raw) t := by
  let u := setReg (setReg s R.i 0) R.j 9000000
  have enter : Run B.finish s B.branch u := by
    apply Run.no
    · exact decide_eq_false (not_not_intro h.plan)
    apply Run.no
    · exact decide_eq_false (show ¬s.regs R.row ≤ 1 by rw [h.row]; exact Nat.not_le.mpr ok.valid.length)
    apply Run.no
    · exact decide_eq_false (not_not_intro h.rv)
    exact Run.assign (Run.assign (Run.label .refl))
  have init : Walk p 0 u := ⟨rfl, rfl, h.out, h.pc, h.map, h.pending⟩
  obtain ⟨t, path, done⟩ := relocateLoop ok.reserve_le hit p.length (Nat.zero_add _) init
  have body : t.regs R.body = bodyBase p := done.body.trans h.body
  have stop : t.regs R.end = bodyBase p + raw.length - 1 := done.stop.trans h.stop
  have out : t.regs R.out = 9000000 + 4 * p.length := done.out.trans h.out
  have room := ok.space
  rw [tableBase] at room
  have len := ok.scalar.size.2
  refine ⟨t, enter.trans path, fun a hi _ => done.frame a (by change a < 9000000; omega),
    done.data, ?_, ?_, ?_, ?_,
    (done.frame 524286 (by change 524286 < 9000000; decide)).trans h.status⟩
  · rw [(compact_size hit).2]; exact out
  · rw [body]
    refine At_frame h.payload fun a _ hi => done.frame a ?_
    change a < 9000000
    omega
  · have := ok.scalar.size.1
    omega
  · omega

/-- The loop is bottom-tested. An empty *remainder* means the fall-through
to `publish`, not an extra visit to the load and narrowing check. -/
private def copyAt : List Nat → Cursor
  | [] => B.publish
  | _ :: _ => B.copy

private def put (s : St) (w : Nat) : St :=
  setReg (setReg (store s (s.regs R.limit) w) R.limit (s.regs R.limit + 1))
    R.body (s.regs R.body + 1)

private theorem copyOne {w : Nat} {xs : List Nat} (read : s.mem (s.regs R.body) = w)
    (small : w < 2^32) (last : s.regs R.end = s.regs R.body + xs.length) :
    Run B.copy s (copyAt xs) (put s w) := by
  apply Run.no
  · exact decide_eq_false (show ¬s.mem (s.regs R.body) > 4294967295 by rw [read]; omega)
  apply Run.store
  apply Run.assign
  apply Run.assign
  change Run (B.copy.drop 4) (put s (s.mem (s.regs R.body))) _ _
  rw [read]
  cases xs with
  | nil =>
    apply Run.no _ .refl
    exact decide_eq_false (show ¬s.regs R.body + 1 ≤ s.regs R.end by simp [last])
  | cons x xs =>
    apply Run.yes (l := .copy) _ .refl
    exact decide_eq_true (show s.regs R.body + 1 ≤ s.regs R.end by
      rw [last, List.length_cons]; omega)

private structure Copied (s t : St) (xs : List Nat) : Prop where
  data : At t.mem (s.regs R.limit) xs
  frame : ∀ a, a < s.regs R.limit → t.mem a = s.mem a
  out : t.regs R.out = s.regs R.out
  limit : t.regs R.limit = s.regs R.limit + xs.length

private theorem copyLoop {xs : List Nat} (mem : At s.mem (s.regs R.body) xs)
    (stop : s.regs R.end + 1 = s.regs R.body + xs.length)
    (sep : s.regs R.end < s.regs R.limit) (bound : ∀ w ∈ xs, w < 2^32) :
    ∃ t, Run (copyAt xs) s B.publish t ∧ Copied s t xs := by
  induction xs generalizing s with
  | nil => exact ⟨s, .refl, At_nil _ _, fun _ _ => rfl, rfl, rfl⟩
  | cons w xs ih =>
    obtain ⟨read, tail⟩ := At_cons.mp mem
    rw [List.length_cons] at stop
    rw [List.forall_mem_cons] at bound
    have step := copyOne (xs := xs) read bound.1 (by omega)
    have rest : At (put s w).mem ((put s w).regs R.body) xs :=
      At_upd_out (a := s.regs R.body + 1) (k := s.regs R.limit) (v := w) tail (.inr (by omega))
    obtain ⟨t, more, done⟩ := ih rest
      (show s.regs R.end + 1 = s.regs R.body + 1 + xs.length by omega)
      (Nat.lt_succ_of_lt sep) bound.2
    refine ⟨t, step.trans more, At_cons.mpr ⟨?_, done.data⟩, ?_, done.out, ?_⟩
    · exact (done.frame _ (Nat.lt_succ_self _)).trans (ite_eq_left rfl)
    · intro a lo
      exact (done.frame a (Nat.lt_succ_of_lt lo)).trans (ite_eq_right (Nat.ne_of_lt lo))
    · change t.regs R.limit = s.regs R.limit + (xs.length + 1)
      exact done.limit.trans (show s.regs R.limit + 1 + xs.length = _ by omega)

private theorem publish {code : List Nat} (data : At s.mem 9000000 (rows.flatten ++ code))
    (out : s.regs R.out = 9000000 + rows.flatten.length)
    (total : s.regs R.limit = 9000000 + (rows.flatten.length + code.length))
    (status : s.mem 524286 = 0) :
    ∃ t, Run B.publish s B.halt t ∧ LowFrame s.mem t.mem ∧ Published rows code t.mem := by
  let t := store (store s 524285 rows.flatten.length) 524287 (rows.flatten.length + code.length)
  refine ⟨t, ?_, ?_, ?_, rfl, status, rfl⟩
  · apply Run.store
    apply Run.store
    apply Run.label
    change Run B.halt (store (store s 524285 (s.regs R.out - 9000000)) 524287
      (s.regs R.limit - 9000000)) B.halt t
    rw [out, total, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact .refl
  · intro a _ off
    exact (ite_eq_right (by omega : a ≠ 524287)).trans (ite_eq_right (by omega : a ≠ 524285))
  · exact At_upd_out (At_upd_out data (.inl (by decide))) (.inl (by decide))

private theorem payload {code : List Nat} (h : Payload rows code s) (pos : 0 < code.length)
    (bound : ∀ w ∈ code, w < 2^32) :
    ∃ t, Run B.payload s B.halt t ∧ LowFrame s.mem t.mem ∧ Published rows code t.mem := by
  let u := setReg s R.limit (s.regs R.out)
  have enter : Run B.payload s (copyAt code) u := by
    have first : copyAt code = B.copy := by cases code <;> first | rfl | contradiction
    rw [first]
    exact Run.assign (Run.label .refl)
  obtain ⟨t, path, done⟩ := copyLoop (s := u) h.data h.stop h.disjoint bound
  have limit : u.regs R.limit = 9000000 + rows.flatten.length := h.out
  have data : At t.mem 9000000 (rows.flatten ++ code) := by
    rw [At_append, ← limit]
    exact ⟨At_frame h.rowsAt fun a _ hi => done.frame a (by rw [limit]; exact hi), done.data⟩
  have total := done.limit
  rw [limit, Nat.add_assoc] at total
  have status := (done.frame 524286 (by rw [limit]; omega)).trans h.status
  obtain ⟨v, last, post, pub⟩ := publish data (done.out.trans h.out) total status
  have keep : LowFrame s.mem t.mem := fun a hi _ => done.frame a (by rw [limit]; omega)
  exact ⟨v, enter.trans (path.trans last), keep.trans post, pub⟩

end FinishPass

/-- From the record pass's pending rows, marker map and in-place patched
input, execute the remaining guest and expose both output spans and all
three status cells. The scalar emission supplies the size and word bounds. -/
theorem finish_frame {p : List Row} {rows : List (List Nat)} {raw : List Nat} {s : St}
    (ok : Input p raw) (hit : compact p = some rows) (h : Finished p raw s) :
    ∃ t, Run B.finish s B.halt t ∧ LowFrame s.mem t.mem ∧ Published rows (patched p raw) t.mem := by
  obtain ⟨t, path, first, ready⟩ := FinishPass.relocate ok hit h
  have pos : 0 < (patched p raw).length := by
    rw [ok.scalar.size.2, ok.scalar.size.1]; omega
  obtain ⟨u, more, last, pub⟩ := FinishPass.payload ready pos (ok.scalar.bound ok.valid.init_bound)
  exact ⟨u, path.trans more, first.trans last, pub⟩

theorem finish : FinishCut := by
  intro p raw rows s ok hit h
  obtain ⟨_,path,_,pub⟩ := finish_frame ok hit h
  exact ⟨_,path,pub⟩

end FormLang.Stage2.SimdGuest
