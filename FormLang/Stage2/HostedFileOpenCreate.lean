import FormLang.Stage2.HostedFileOpenCheck

/-!
# Slot 20: exclusive creation and the first descriptor stat

The command uses the pinned parent and a private 0600 mode. The first
failure edge skips all descriptor work. Only a descriptor within range
causes `created` to be cleared and `fstat` to be issued. This phase ends
before any write to the returned descriptor.
-/
namespace FormLang.Stage2.HostedFile.Open
open HostPort

private def createArgs (s : St) : St :=
  let a := store (store s 9980 257) 9981 (s.regs R.parent)
  store (store (store a 9982 268859456) 9983 524482) 9984 384

private def received (s : St) (r : Reply) : St :=
  setReg (serve (createArgs s) (sys (createArgs s) r).after) R.fd r.rc

private def initial (s : St) (r : Reply) : St :=
  setReg (setReg (received s r) R.created 0) R.state 4

private theorem create_record (s : St) (o : OpenReplies) (parent : s.regs R.parent = o.directory.rc) :
    Recorded (sys (createArgs s) o.create) (.meta (.create o.directory.rc) o.create) := by
  rw [← parent]
  exact .meta _ _ _ rfl

private theorem create_reject (s : St) (r : Reply) (bad : r.rc > 2147483647) :
    Run B.create s B.close_parent (received s r) [sys (createArgs s) r] := by
  refine .slot (.slot (.slot (.slot (.slot ?_))))
  exact .sys r (.assign' ⟨trivial,show 9987 < 33554432 by decide⟩ (.yes (decide_eq_true bad) .refl))

private theorem create_accept (s : St) (r : Reply) (ok : ¬ r.rc > 2147483647) :
    Run B.create s B.descriptor_stat (initial s r) [sys (createArgs s) r] := by
  refine .slot (.slot (.slot (.slot (.slot ?_))))
  refine .sys r (.assign' ⟨trivial,show 9987 < 33554432 by decide⟩ (.no (decide_eq_false ok) ?_))
  exact .assign (.assign (.jump .refl))

private theorem received_keeps (s : St) (r : Reply) {i : Nat} (slots : i < 9980 ∨ 9999 < i) :
    Keeps s (received s r) [sys (createArgs s) r] i := by
  have off : ∀ j, 9980 ≤ j → j ≤ 9999 → i ≠ j := by omega
  have h := open_keeps (s := s) (createArgs s) r rfl slots (by simp [createArgs, store, Isa.upd, off])
  exact ⟨h.frame,h.before⟩

abbrev CreateLive (i : Fin 21) : Prop := i ≠ R.fd ∧ i ≠ R.created ∧ i ≠ R.state

structure CreatePost (s : St) (o : OpenReplies) (t : St) (es : List Event) : Prop where
  reg : ∀ i, CreateLive i → t.regs i = s.regs i
  keeps : ∀ {i}, (i < 9980 ∨ 9999 < i) → (i < 54000 ∨ 54017 < i) → i ≠ 55000 → Keeps s t es i
  fd : t.regs R.fd = o.create.rc
  opened : o.create.rc ≤ 2147483647 → t.regs R.created = 0 ∧
    t.mem 54000 = o.initial.fields.id.1 ∧ t.mem 54001 = o.initial.fields.id.2

private theorem create_post (s : St) (o : OpenReplies) :
    CreatePost s o (Stat.out .descriptor (initial s o.create) o.initial)
      (sys (createArgs s) o.create :: Stat.events .descriptor (initial s o.create) o.initial) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i live
    simp [Stat.regs, initial, received, setReg, live.1, live.2.1, live.2.2, serve, createArgs, store]
  · intro i slots stat md
    have first := received_keeps s o.create slots
    have h : Keeps s (initial s o.create) [sys (createArgs s) o.create] i := ⟨first.frame,first.before⟩
    exact h.trans (stat_keeps .descriptor _ o.initial (show 4 ≠ 1 by decide) slots stat md)
  · rw [Stat.regs]; rfl
  · intro _
    rw [Stat.regs, Stat.dev, Stat.ino]
    exact ⟨rfl,rfl,rfl⟩

/-- The `fd` and the stage identity facts concern the actual returned
packets. A descriptor stat failure routes to `abort_stage`, not a write. -/
theorem create_run (s : St) (o : OpenReplies) (parent : s.regs R.parent = o.directory.rc) :
    ∃ t es, Run B.create s (createTarget o) t es ∧ Records es (createActions o) ∧
      CreatePost s o t es := by
  by_cases bad : o.create.rc > 2147483647
  · rw [createTarget, ite_eq_left bad, createActions, ite_eq_left bad]
    exact ⟨_,_,create_reject s o.create bad,.single (create_record s o parent),
      fun _ h => ite_eq_right h.1,fun slots _ _ => received_keeps _ _ slots, rfl,
      fun h => False.elim (Nat.not_le_of_gt bad h)⟩
  rw [createTarget, ite_eq_right bad, createActions, ite_eq_right bad]
  have path := Stat.run .descriptor (initial s o.create) o.initial
  rw [Stat.target_four _ _ rfl] at path
  exact ⟨_,_,(create_accept s o.create bad).trans path,
    .cons (create_record s o parent) (Stat.descriptor_records _ _), create_post s o⟩

variable {s t u : St} {o : OpenReplies} {r : Reply} {es : List Event}

private theorem stage_copy {a b : Mem} (h : StageBytes s r a)
    (keep : ∀ i, 53000 ≤ i → i < 54000 → b i = a i) : StageBytes s r b := by
  have len := stage_length s r
  have low := (src_bounds s).1
  exact (bytes_eq (fun j hj => keep _ (by omega) (by omega))).trans h

theorem CreatePost.frame (h : CreatePost t o u es) : Frame t u es := by
  intro i slots _ scratch
  exact h.keeps slots (by omega) (by omega)

theorem CreatePost.data (h : CreatePost t o u es) (data : StageBytes s r t.mem) :
    StageBytes s r u.mem := by
  apply stage_copy data
  intro i lo hi
  exact (h.keeps (i := i) (by omega) (by omega) (by omega)).frame

theorem CreatePost.before (h : CreatePost t o u es) (data : StageBytes s r t.mem) {e : Event}
    (he : e ∈ es) : StageBytes s r e.before := by
  apply stage_copy data
  intro i lo hi
  exact (h.keeps (i := i) (by omega) (by omega) (by omega)).before _ he

end FormLang.Stage2.HostedFile.Open
