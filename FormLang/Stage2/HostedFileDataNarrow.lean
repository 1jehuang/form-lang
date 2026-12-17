import FormLang.Stage2.HostedFileDataLoops
import FormLang.Stage2.HostedFileDataPadding

/-!
# Slot 20, lines 178 to 197: validate the source before packing

The fast path at width eight uses bounded caller RAM, not a successful
packing hypothesis. At the other widths `check_word` decides acceptance
from every live source cell. An empty request clears both padding words
without issuing a zero-length port command.
-/
namespace FormLang.Stage2.HostedFile.Data
open HostPort
open Artifact (Bytes)
open HostPath (cells)

private def cleared (s : St) : St :=
  store (store s (10000000+s.regs R.last) 0) (12000000+s.regs R.last) 0

private def limit (s : St) : Nat := if s.regs R.width = 1 then 255 else 4294967295

private def testing (s : St) := setReg (cleared s) R.q (limit s)

private def branch (s : St) : Cursor :=
  if s.regs R.count = 0 then B.directory else if s.regs R.width = 8 then B.pack_data
  else if fits (testing s) then B.pack_data else B.halt

private structure Prepared (s u : St) : Prop where
  mem : u.mem = (cleared s).mem
  regs : ∀ i, i ≠ R.p → i ≠ R.q → u.regs i = s.regs i

private theorem clear_run (s : St) (room : s.regs R.last < 2000000) :
    Run B.narrow s (B.narrow.drop 2) (cleared s) [] := by
  have a : 10000000+s.regs R.last ≠ 9999 := by omega
  have b : 12000000+s.regs R.last ≠ 9999 := by omega
  have c : 10000000+s.regs R.last < 2^64 := by omega
  have d : 12000000+s.regs R.last < 2^64 := by omega
  have e : 10000000+s.regs R.last < 33554432 := by omega
  have f : 12000000+s.regs R.last < 33554432 := by omega
  exact .store' a ⟨⟨trivial,trivial,c⟩,trivial,e⟩
    (.store' b ⟨⟨trivial,trivial,d⟩,trivial,f⟩ .refl)

private theorem test_run (s : St) (nz : s.regs R.count ≠ 0) (small : s.regs R.width ≠ 8) :
    Run (B.narrow.drop 2) (cleared s) B.check_data (testing s) [] := by
  refine .no (decide_eq_false nz) (.no (decide_eq_false small) (.assign ?_))
  by_cases byte : s.regs R.width = 1
  · rw [testing, limit, ite_eq_left byte]
    exact .yes (decide_eq_true byte) .refl
  · rw [testing, limit, ite_eq_right byte]
    refine .no (decide_eq_false byte) (.assign (.label ?_))
    have eq : setReg (setReg (cleared s) R.q 255) R.q 4294967295 =
        setReg (cleared s) R.q 4294967295 := by
      refine NamedScalar.State.ext ?_ rfl
      funext i
      by_cases h : i = R.q <;> simp [setReg,h]
    rw [← eq]
    exact .refl

private theorem validation (s : St) (room : s.regs R.last < 2000000)
    (bound : s.regs R.data + s.regs R.count ≤ 10000000) :
    ∃ u, Run B.narrow s (branch s) u [] ∧ Prepared s u := by
  have clear := clear_run s room
  have ready : Prepared s (cleared s) := ⟨rfl,fun _ _ _ => rfl⟩
  unfold branch
  by_cases empty : s.regs R.count = 0
  · rw [ite_eq_left empty]
    exact ⟨_, clear.thenSilent (.yes (decide_eq_true empty) .refl), ready⟩
  rw [ite_eq_right empty]
  by_cases full : s.regs R.width = 8
  · rw [ite_eq_left full]
    exact ⟨_, clear.thenSilent (.no (decide_eq_false empty) (.yes (decide_eq_true full) .refl)), ready⟩
  rw [ite_eq_right full]
  obtain ⟨k,scan⟩ := check_run (testing s) (Nat.pos_of_ne_zero empty) bound
  refine ⟨_, (clear.thenSilent (test_run s empty full)).thenSilent scan, rfl, ?_⟩
  intro i p q
  simp [testing, cleared, store, setReg, p, q]

variable {s u : St} {bs : Bytes}

private theorem clear_frame (s : St) {i : Nat} (room : s.regs R.last < 2000000)
    (off : i < 10000000 ∨ 14000000 ≤ i) : (cleared s).mem i = s.mem i := by
  change Isa.upd (Isa.upd s.mem _ _) _ _ i = _
  rw [Isa.upd, ite_eq_right (by omega), Isa.upd, ite_eq_right (by omega)]

private theorem zeros (s : St) : (cleared s).mem (10000000+s.regs R.last) = 0 ∧
    (cleared s).mem (12000000+s.regs R.last) = 0 := by
  simp [cleared, store, Isa.upd]

/-- Exact span and byte count of every accepted pack, including `[]`. -/
theorem packed_size (span : Measured s) (hit : packed s = some bs) :
    bs.length = s.regs R.size := by
  have len := HostPacking.pack_length hit
  rw [cells_length] at len
  exact len.trans (HostPacking.measure_exact.mp span).2.2.2.2.2.1.symm

private theorem accepts (width : HostPacking.Width (s.regs R.width)) :
    (packed s).isSome = true ↔
      ∀ i < s.regs R.count, s.mem (s.regs R.data+i) < 256^s.regs R.width := by
  rw [Option.isSome_iff_exists]
  simp only [packed, HostPacking.pack_exact, width, true_and, exists_and_left, exists_eq,
    and_true, cells, List.forall_mem_map, List.mem_range]

private theorem fits_eq (s : St) (span : Measured s) (small : s.regs R.width ≠ 8) :
    fits (testing s) = (packed s).isSome := by
  obtain ⟨_,width,_,_,bound,_,_⟩ := HostPacking.measure_exact.mp span
  have room : s.regs R.last < 2000000 := (HostPacking.measure_room span).2
  have lim : limit s + 1 = 256^s.regs R.width := by
    unfold limit
    rcases width with byte | word | full
    · rw [byte]; rfl
    · rw [word]; rfl
    · contradiction
  apply Bool.eq_iff_iff.mpr
  rw [fits_iff, accepts width]
  change (∀ i < s.regs R.count, (cleared s).mem (s.regs R.data+i) ≤ limit s) ↔ _
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  change s.regs R.data + s.regs R.count ≤ 10000000 at bound
  rw [clear_frame s room (.inl (by omega)), ← lim, Nat.lt_succ_iff]

private theorem branch_eq (s : St) (bounded : Bounded s.mem) (span : Measured s) :
    branch s = if (packed s).isSome then
      (if s.regs R.count = 0 then B.directory else B.pack_data) else B.halt := by
  obtain ⟨_,width,_,_,bound,_,_⟩ := HostPacking.measure_exact.mp span
  change s.regs R.data + s.regs R.count ≤ 10000000 at bound
  unfold branch
  by_cases empty : s.regs R.count = 0
  · have hit := (accepts width).mpr (by intro i hi; omega)
    simp only [ite_eq_left hit, ite_eq_left empty]
  simp only [ite_eq_right empty]
  by_cases full : s.regs R.width = 8
  · have hit : (packed s).isSome = true := by
      apply (accepts width).mpr
      intro i hi
      rw [full]
      exact bounded _ (by omega)
    rw [ite_eq_left hit, ite_eq_left full]
  rw [ite_eq_right full, fits_eq s span full]

private def args (u : St) :=
  store (store (store (store u 9995 10000000) 9996 (u.regs R.data)) 9997 (u.regs R.count))
    9998 (u.regs R.width)

private theorem pack_run (u : St) (m : Mem) :
    Run B.pack_data u B.directory (serve (args u) m) [⟨5, Isa.upd (args u).mem 9999 5, m⟩] := by
  refine .slot (.slot ?_)
  exact .slot (.slot (.port m (.label .refl)))

private theorem args_off (u : St) {i : Nat} (off : i < 9995 ∨ 9999 < i) :
    (args u).mem i = u.mem i := by
  have other : ∀ a, 9995 ≤ a → a ≤ 9998 → i ≠ a := by omega
  simp [args, store, Isa.upd, other]

private theorem before (u : St) {i : Nat} (off : i < 9995 ∨ 9999 < i) :
    (transfer (args u) 5).before i = u.mem i := by
  change Isa.upd (args u).mem 9999 5 i = _
  rw [Isa.upd, ite_eq_right (by omega), args_off u off]

private theorem pack_event (prep : Prepared s u) (span : Measured s)
    (nz : s.regs R.count ≠ 0) (hit : packed s = some bs) :
    Recorded (transfer (args u) 5) (.pack 10000000 (s.regs R.data) (s.regs R.count)
      (s.regs R.width) bs) ∧
    (transfer (args u) 5).after = putBytes (transfer (args u) 5).before 10000000 bs := by
  have slots : Slots (args u) 10000000 (s.regs R.data) (s.regs R.count) (s.regs R.width) :=
    ⟨rfl,prep.regs R.data (by decide) (by decide), prep.regs R.count (by decide) (by decide),
      prep.regs R.width (by decide) (by decide)⟩
  obtain ⟨_,_,lo,_,bound,_,_⟩ := HostPacking.measure_exact.mp span
  change s.regs R.data + s.regs R.count ≤ 10000000 at bound
  have src : 9999 < s.regs R.data := by omega
  have words : cells (args u).mem (s.regs R.data) (s.regs R.count) =
      cells s.mem (s.regs R.data) (s.regs R.count) := by
    apply cells_eq
    intro j hj
    rw [args_off u (.inr (by omega)), prep.mem,
      clear_frame s (HostPacking.measure_room span).2 (.inl (by omega))]
  have pack : HostPacking.pack (s.regs R.width)
      (cells (args u).mem (s.regs R.data) (s.regs R.count)) = some bs := by
    rw [words]; exact hit
  have allowed : Allowed (transfer (args u) 5) :=
    .pack slots (by decide) src (by omega) (by omega) (Nat.pos_of_ne_zero nz) (.inr bound) pack
  exact ⟨.pack slots pack allowed, slots.pack_after src pack⟩

private theorem post {t : St} {es : List Event} (prep : Prepared s u) (span : Measured s)
    (regs : t.regs = u.regs) (off : ∀ {i}, (i < 9995 ∨ 9999 < i) →
      (i < 10000000 ∨ 12000000 ≤ i) → Keeps u t es i)
    (output : ∀ bs, packed s = some bs → ∃ m : Mem, m (10000000+s.regs R.last) = 0 ∧
      t.mem = putBytes m 10000000 bs) : NarrowPost s t es := by
  have room : s.regs R.last < 2000000 := (HostPacking.measure_room span).2
  refine ⟨fun i p q => (congrFun regs i).trans (prep.regs i p q), ?_, ?_, ?_, ?_⟩
  · intro i slots away
    have first : Keeps s u [] i := .silent (by rw [prep.mem, clear_frame s room away])
    exact first.trans (off slots (by omega))
  · rw [(off (i := 12000000+s.regs R.last) (by omega) (by omega)).frame, prep.mem]
    exact (zeros s).2
  · intro bs hit
    obtain ⟨m,_,out⟩ := output bs hit
    rw [out, ← packed_size span hit, bytes_putBytes]
  · intro bs hit i hi
    obtain ⟨m,zero,out⟩ := output bs hit
    have last : s.regs R.last = bs.length/8 := by
      rw [packed_size span hit]; exact (HostPacking.measure_exact.mp span).2.2.2.2.2.2
    rw [last] at zero hi
    rw [out, putBytes_padded zero i hi]

private theorem silent_post (prep : Prepared s u) (span : Measured s)
    (silent : packed s = none ∨ s.regs R.count = 0) : NarrowPost s u [] := by
  refine post prep span rfl (fun _ _ => .silent rfl) ?_
  intro bs hit
  have empty : bs = [] := by
    rcases silent with no | zero
    · rw [no] at hit; contradiction
    · apply List.length_eq_zero_iff.mp
      rw [HostPacking.pack_length hit, cells_length, zero, Nat.mul_zero]
  refine ⟨u.mem, by rw [prep.mem]; exact (zeros s).1, ?_⟩
  rw [empty]
  funext i
  exact (putBytes_frame (by simp only [List.length_nil]; omega)).symm

private theorem packed_post (prep : Prepared s u) (span : Measured s) (hit : packed s = some bs)
    (out : (transfer (args u) 5).after = putBytes (transfer (args u) 5).before 10000000 bs) :
    NarrowPost s (serve (args u) (transfer (args u) 5).after) [transfer (args u) 5] := by
  refine post prep span rfl ?_ ?_
  · intro i slots away
    have size := (HostPacking.measure_exact.mp span).1
    have len := packed_size span hit
    refine ⟨?_, fun e he => ?_⟩
    · change (transfer (args u) 5).after i = _
      rw [out, putBytes_frame (by omega), before u slots]
    · obtain rfl := List.mem_singleton.mp he
      exact before u slots
  · intro b hb
    obtain rfl := Option.some.inj (hb.symm.trans hit)
    refine ⟨_, ?_, out⟩
    rw [before u (by omega), prep.mem]
    exact (zeros s).1

/-- The complete validation path. Neither acceptance nor an event on
command 5 is assumed. `Records` proves that every issued transfer has
positive, disjoint, valid spans and packs the actual, untruncated cells. -/
theorem narrow (s : St) (bounded : Bounded s.mem) (span : Measured s) :
    ∃ t es, Run B.narrow s (narrowTarget s) t es ∧ Records es (narrowActions s) ∧
      NarrowPost s t es := by
  obtain ⟨u,run,prep⟩ := validation s (HostPacking.measure_room span).2
    (HostPacking.measure_exact.mp span).2.2.2.2.1
  rw [branch_eq s bounded span] at run
  unfold narrowTarget narrowActions
  cases h : packed s with
  | none =>
    rw [h] at run
    exact ⟨u,[],run,.nil,silent_post prep span (.inl h)⟩
  | some bs =>
    rw [h] at run
    by_cases empty : s.regs R.count = 0
    · rw [ite_eq_left empty] at run
      simp only [ite_eq_left empty]
      exact ⟨u,[],run,.nil,silent_post prep span (.inr empty)⟩
    · rw [ite_eq_right empty] at run
      simp only [ite_eq_right empty]
      obtain ⟨recorded,out⟩ := pack_event prep span empty h
      exact ⟨_,_,run.trans (pack_run u (transfer (args u) 5).after), .single recorded,
        packed_post prep span h out⟩

end FormLang.Stage2.HostedFile.Data
