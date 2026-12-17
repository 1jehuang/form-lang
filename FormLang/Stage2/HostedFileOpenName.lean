import FormLang.Stage2.HostedFileOpenSpec

/-!
# Slot 20: returned getrandom, unpack, formatting and pack

A short or failed response stops before command 6. A full response goes
through the checked `hex` loop, so command 5 is justified by the words in
its own source span and produces the sibling bytes in the private buffer.
-/
namespace FormLang.Stage2.HostedFile.Open
open HostPort
open Artifact (codes)
open HostPath (cells)

private def randomArgs (s : St) : St :=
  let d := store s 50007 7
  store (store (store (store d 9980 318) 9981 268875456) 9982 16) 9983 0

private def randomOut (s : St) (r : Reply) := serve (randomArgs s) (sys (randomArgs s) r).after

private def unpackArgs (s : St) : St :=
  store (store (store (store s 9995 55100) 9996 55000) 9997 16) 9998 1

private def unpacked (s : St) : St := serve (unpackArgs s) (transfer (unpackArgs s) 6).after

private def packArgs (t : St) : St :=
  let u := store (store t 9995 53000) 9996 (t.regs R.p)
  store (store u 9997 (t.regs R.q - t.regs R.p + 1)) 9998 1

private def packed (t : St) : St := serve (packArgs t) (transfer (packArgs t) 5).after

/-! ## Source steps and exact reached commands -/

private theorem random_run (s : St) (r : Reply) :
    Run B.stage_name s B.random_reply (randomOut s r) [sys (randomArgs s) r] := by
  refine .slot (.slot (.slot (.slot (.slot ?_))))
  exact .sys r .refl

private theorem random_record (s : St) (r : Reply) :
    Recorded (sys (randomArgs s) r) (.meta .random r) := .meta _ _ _ rfl

private theorem unpack_run (s : St) (ok : s.mem 9987 = 16) :
    Run B.random_reply s B.stage_text (unpacked s) [transfer (unpackArgs s) 6] := by
  have miss : decide (s.mem 9987 ≠ 16) = false := decide_eq_false (fun ne => ne ok)
  refine .no' miss ⟨⟨trivial, of_decide_eq_true rfl⟩,trivial⟩ ?_
  exact .slot (.slot (.slot (.slot (.unpack .refl))))

private theorem unpack_slots (s : St) : Slots (unpackArgs s) 55100 55000 16 1 :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem unpack_record (s : St) :
    Recorded (transfer (unpackArgs s) 6) (.unpack 55100 55000 16 1) :=
  .unpack (unpack_slots s) (.unpack (unpack_slots s) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide))

private theorem pack_run (t : St) (q : t.regs R.q = 56042) :
    Run B.pack_stage t B.create (packed t) [transfer (packArgs t) 5] := by
  have inc : t.regs R.q - t.regs R.p + 1 < 2^64 := by omega
  refine .slot (.slot ?_)
  exact .store' (of_decide_eq_true rfl) ⟨trivial,⟨⟨trivial,trivial⟩,trivial,inc⟩,
    of_decide_eq_true rfl⟩ (.slot (.pack .refl))

variable {s t : St} {r : Reply}

private theorem pack_slots (h : Formatted s t r) :
    Slots (packArgs t) 53000 (src s) (56042 - src s + 1) 1 := by
  refine ⟨rfl, h.p, ?_, rfl⟩
  change t.regs R.q - t.regs R.p + 1 = _
  rw [h.p, h.q]

private theorem pack_data (h : Formatted s t r) :
    HostPacking.pack 1 (cells (packArgs t).mem (src s) (56042 - src s + 1)) =
      some (stage s r ++ [0]) := by
  have lo := (src_bounds s).1
  change HostPacking.pack 1 (cells (Isa.upd (Isa.upd (Isa.upd (Isa.upd t.mem 9995 53000)
    9996 (t.regs R.p)) 9997 (t.regs R.q - t.regs R.p + 1)) 9998 1) _ _) = _
  rw [cells_upd (.inl (by omega)), cells_upd (.inl (by omega)), cells_upd (.inl (by omega)),
    cells_upd (.inl (by omega)), h.data, HostPath.pack_codes]

private theorem pack_record (h : Formatted s t r) :
    Recorded (transfer (packArgs t) 5)
      (.pack 53000 (src s) (56042 - src s + 1) 1 (stage s r ++ [0])) := by
  obtain ⟨lo,hi⟩ := src_bounds s
  exact .pack (pack_slots h) (pack_data h) (.pack (pack_slots h) (by decide) (by omega)
    (by omega) (by omega) (by omega) (.inl (by omega)) (pack_data h))

/-! ## Reply to ASCII to private buffer -/

private theorem random_result (s : St) (r : Reply) (i : Nat) :
    (randomOut s r).mem i = if i = 9987 then r.rc else
      if 55000 ≤ i ∧ i < 55002 then r.words i else Isa.upd (randomArgs s).mem 9999 4 i := rfl

private theorem random_words (s : St) (r : Reply) :
    bytes (unpackArgs (randomOut s r)).mem 55000 16 = bytes r.words 55000 16 := by
  apply bytes_eq
  intro j hj
  have off : ∀ k, k < 55000 → 55000+j ≠ k := by omega
  simp [unpackArgs, store, Isa.upd, off, random_result, show 55000+j < 55002 by omega]

private theorem unpack_input (s : St) (r : Reply) :
    cells (unpacked (randomOut s r)).mem 55100 16 = codes (bytes r.words 55000 16) := by
  have h := (unpack_slots (randomOut s r)).unpack_cells (by decide)
  rw [Nat.one_mul, random_words] at h
  have codes_eq := HostPath.unpack_codes (bytes r.words 55000 16)
  rw [bytes_length] at codes_eq
  exact h.trans codes_eq

private theorem packed_bytes (h : Formatted s t r) : StageBytes s r (packed t).mem := by
  have low := (src_bounds s).1
  change bytes (transfer (packArgs t) 5).after 53000 _ = _
  rw [(pack_slots h).pack_after (by omega) (pack_data h)]
  have eq := bytes_putBytes (Isa.upd (packArgs t).mem 9999 5) 53000 (stage s r ++ [0])
  rw [List.length_append, List.length_singleton] at eq
  exact eq

/-! ## Command-entry and phase-end frames -/

private theorem random_frame (s : St) (r : Reply) :
    Frame s (randomOut s r) [sys (randomArgs s) r] := by
  intro i slots diag off
  have other : ∀ j, 9980 ≤ j → j ≤ 9999 → i ≠ j := by omega
  have before : Isa.upd (randomArgs s).mem 9999 4 i = s.mem i := by
    simp [randomArgs, store, Isa.upd, other, diag]
  refine ⟨?_,fun e he => ?_⟩
  · rw [random_result, ite_eq_right (by omega), ite_eq_right (by omega), before]
  · rw [List.mem_singleton.mp he]; exact before

private theorem unpack_keeps (s : St) {i : Nat} (slots : i < 9980 ∨ 9999 < i)
    (off : i < 53000 ∨ 56042 < i) :
    Keeps s (unpacked s) [transfer (unpackArgs s) 6] i := by
  have other : ∀ j, 9995 ≤ j → j ≤ 9999 → i ≠ j := by omega
  have args : (unpackArgs s).mem i = s.mem i := by simp [unpackArgs, store, Isa.upd, other]
  refine ⟨((unpack_slots s).unpack_frame (by decide) (by omega) (by omega)).trans args,
    fun e he => ?_⟩
  rw [List.mem_singleton.mp he]
  exact (show Isa.upd (unpackArgs s).mem 9999 6 i = _ from ite_eq_right (by omega)).trans args

private theorem pack_keeps (h : Formatted s t r) {i : Nat} (slots : i < 9980 ∨ 9999 < i)
    (off : i < 53000 ∨ 56042 < i) : Keeps t (packed t) [transfer (packArgs t) 5] i := by
  have other : ∀ j, 9995 ≤ j → j ≤ 9999 → i ≠ j := by omega
  have args : (packArgs t).mem i = t.mem i := by simp [packArgs, store, Isa.upd, other]
  have low := (src_bounds s).1
  have away : i < 53000 ∨ 53000 + ((stage s r ++ [0]).length + 7)/8 ≤ i := by
    rw [List.length_append, List.length_singleton, stage_length]; omega
  refine ⟨((pack_slots h).pack_frame (by omega) (pack_data h) (by omega) away).trans args,
    fun e he => ?_⟩
  rw [List.mem_singleton.mp he]
  exact (show Isa.upd (packArgs t).mem 9999 5 i = _ from ite_eq_right (by omega)).trans args

private theorem setup (s : St) (r : Reply) (lo : 100000 ≤ s.regs R.name) :
    let u := unpacked (randomOut s r)
    src u = src s ∧ stage u r = stage s r := by
  have kept := (random_frame s r (i := s.regs R.name) (by omega) (by omega) (by omega)).trans
    (unpack_keeps _ (by omega) (by omega))
  have name : (unpacked (randomOut s r)).regs R.name = s.regs R.name := rfl
  simp only [src, stage, basename, name, kept.frame, and_self]

structure NamePost (s : St) (r : Reply) (t : St) (es : List Event) : Prop where
  reg : ∀ i, Live i → t.regs i = s.regs i
  keeps : Frame s t es
  error : t.mem 50007 = 7
  data : r.rc = 16 → StageBytes s r t.mem
  earlier : ∀ e ∈ es, e.command = 4 → ¬ StageSite e

private theorem not_site (s : St) (r : Reply) : ¬ StageSite (sys (randomArgs s) r) := by
  rintro (h|h)
  · exact (by decide : 318 ≠ 257) h.1
  · exact (by decide : 318 ≠ 5) h

private theorem name_post (s : St) (r : Reply) (lo : 100000 ≤ s.regs R.name)
    (h : Formatted (unpacked (randomOut s r)) t r) :
    NamePost s r (packed t) [sys (randomArgs s) r, transfer (unpackArgs (randomOut s r)) 6,
      transfer (packArgs t) 5] := by
  refine ⟨h.reg, ?_, ?_, ?_, ?_⟩
  · intro i slots diag off
    have first := (random_frame s r slots diag off).trans (unpack_keeps _ slots off)
    exact (first.trans (Keeps.silent (h.frame i (by omega)))).trans (pack_keeps h slots off)
  · have eq := (pack_keeps h (i := 50007) (by decide) (by decide)).frame
    rw [eq, h.frame _ (by decide), (unpack_keeps _ (by decide) (by decide)).frame]
    rfl
  · intro _
    have ok := packed_bytes h
    unfold StageBytes at ok
    rw [(setup s r lo).2] at ok
    exact ok
  · intro e he cmd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact not_site _ _
    · exact False.elim ((by decide : 6 ≠ 4) cmd)
    · exact False.elim ((by decide : 5 ≠ 4) cmd)

/-- Branch on the actual RAX value before exposing any random bytes. -/
theorem name_run (s : St) (r : Reply) (lo : 100000 ≤ s.regs R.name)
    (hi : s.regs R.name < 10000000) :
    ∃ t es, Run B.stage_name s (if r.rc ≠ 16 then B.close_parent else B.create) t es ∧
      Records es (nameActions s r) ∧ NamePost s r t es := by
  by_cases bad : r.rc ≠ 16
  · rw [ite_eq_left bad, nameActions, ite_eq_left bad]
    have stop : Run B.random_reply (randomOut s r) B.close_parent (randomOut s r) [] :=
      .yes' (decide_eq_true bad) ⟨⟨trivial,of_decide_eq_true rfl⟩,trivial⟩ .refl
    refine ⟨_,_,(random_run s r).thenSilent stop, .single (random_record s r),
      fun _ _ => rfl,random_frame s r,rfl,fun h => False.elim (bad h),?_⟩
    intro e he _; rw [List.mem_singleton.mp he]; exact not_site _ _
  rw [ite_eq_right bad, nameActions, ite_eq_right bad]
  obtain ⟨t,run,h⟩ := format_run (unpacked (randomOut s r)) r lo hi (unpack_input s r)
  have record := pack_record h
  rw [(setup s r lo).1, (setup s r lo).2] at record
  have ok : r.rc = 16 := by omega
  have unpack := unpack_run (randomOut s r) ok
  exact ⟨_,_,(random_run s r).trans ((unpack.thenSilent run).trans (pack_run t h.q)),
    .cons (random_record _ _) (.cons (unpack_record _) (.single record)), name_post s r lo h⟩

end FormLang.Stage2.HostedFile.Open
