import FormLang.Stage2.HostedCompileGuardFailureName
import FormLang.Stage2.HostedCompileGuardFailureLongRead

/-! A too-long *path* is different from a too-long *name*. When the
name fits and budget remains, slot 23 issues a fully populated mode-2
request. The bounded scanner in slot 20 cannot accept this exact path.
Its failed report is what sets the compiler's diagnostic to 27. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open SelfHost SelfHost.Stage1
open Artifact (codes)
open ProofInbox (Root Path cursor data suffix sibling limit identifier_bytes identifier_codes)
open ProofImports (File identifier)
open ProofDriver (RAM write write_at write_preserves)
open ProofJobs (Cells)
open SiblingName (found identified entered suffixed afterLiteral result free_low)
open SiblingFile (before event)

/-- Priority, final command and diagnostic, with the exact cursor-dependent
controls on the one branch that calls the file slot. -/
inductive GuardExit (r : Root) (name : Cells) (free left : Nat) (t : St) : List Event → Prop where
  | letters (long : 250 < name.length) (diag : t.mem 75 = 26) : GuardExit r name free left t []
  | exhausted (size : name.length ≤ 250) (empty : left = 0) (diag : t.mem 75 = 22) :
      GuardExit r name free left t []
  | pathname {ev : Event} (size : name.length ≤ 250) (positive : left ≠ 0)
      (long : 4096 ≤ (sibling r.dir name).length) (call : LongRead ev)
      (header : HostPath.Header ev.before) (ptr : ev.before 50001 = 200000)
      (words : HostPath.Through ev.before 200000 (sibling r.dir name))
      (dest : ev.before 50002 = free + name.length + 1)
      (cap : ev.before 50003 = min (min (2497152 - 2 - ev.before 50002) left) 131072)
      (width : ev.before 50004 = 1) (failed : ev.after 50005 = 0)
      (memory : t.mem = Isa.upd ev.after 75 27) : GuardExit r name free left t [ev]

namespace GuardExit
variable {r : Root} {name : Cells} {free left : Nat} {t : St} {tail : List Event}

theorem last (h : GuardExit r name free left t tail) :
    tail = [] ∨ ∃ ev, tail = [ev] ∧ LongRead ev := by
  cases h with
  | letters | exhausted => exact .inl rfl
  | pathname _ _ _ call => exact .inr ⟨_,rfl,call⟩

theorem diagnostic (h : GuardExit r name free left t tail) :
    t.mem 75 = if 250 < name.length then 26 else if left = 0 then 22 else 27 := by
  cases h with
  | letters long diag => rw [ite_eq_left long]; exact diag
  | exhausted size empty diag => rw [ite_eq_right (Nat.not_lt.mpr size),ite_eq_left empty]; exact diag
  | pathname size positive _ _ _ _ _ _ _ _ _ memory =>
    rw [ite_eq_right (Nat.not_lt.mpr size),ite_eq_right positive,memory]; rfl

end GuardExit

namespace GuardFailure
variable {q : Path} {r : Root} {s : St} {files : List File} {name : Cells}

private theorem clean (valid : r.Valid q) (id : identifier name = true) :
    0 ∉ sibling r.dir name := by
  have dir : 0 ∉ r.dir := fun h => valid.clean (valid.raw.symm ▸ List.mem_append_left _ h)
  have stem : 0 ∉ name.map Nat.toUInt8 := by
    intro h
    have hit : 0 ∈ name := by
      rw [← identifier_codes id]; exact List.mem_map_of_mem h
    exact absurd ((identifier_bytes id).2 0 hit).1 (by decide)
  simp [sibling,dir,stem,suffix]

private theorem draft (valid : r.Valid q) (size : name.length ≤ 250) :
    At (entered s r files name).mem 200000 (codes r.dir ++ name) := by
  let m := write (found s r).mem (200000 + r.dir.length) name
  have len : (codes r.dir).length = r.dir.length := List.length_map _
  have dir : At (found s r).mem 200000 (codes r.dir) := write_at
  have path : At m 200000 (codes r.dir ++ name) := by
    rw [At_append,len]
    exact ⟨write_preserves dir (.inl (by omega)),write_at⟩
  have sep : 200000 + (codes r.dir ++ name).length ≤ (cursor files).free := by
    have := span valid size
    have := free_low files
    rw [List.length_append,len]; omega
  have copied : At (identified s r files name).mem 200000 (codes r.dir ++ name) :=
    write_preserves path (.inl sep)
  exact At_upd_out copied (.inr (show 200000 + (codes r.dir ++ name).length ≤
    (cursor files).free + name.length by omega))

private theorem controlsFrame (i : Nat) (diag : i ≠ 75) (off : i < 50000 ∨ 50005 ≤ i) :
    (result s r files name).mem i = (suffixed s r files name).mem i := by
  change Isa.upd (Isa.upd (Isa.upd (Isa.upd (Isa.upd (Isa.upd (suffixed s r files name).mem
    75 22) 50000 2) 50001 200000) 50002 (data (cursor files) name)) 50003
    (limit (cursor files) name)) 50004 1 i = _
  simp only [Isa.upd]
  repeat rw [ite_eq_right (by omega)]

private theorem pathWords (valid : r.Valid q) (id : identifier name = true) (size : name.length ≤ 250) :
    HostPath.Through (before (result s r files name).mem) 200000 (sibling r.dir name) := by
  have bytes : codes (sibling r.dir name) ++ [0] = (codes r.dir ++ name) ++ (codes suffix ++ [0]) := by
    have eq := identifier_codes id
    simp only [sibling,codes,List.map_append,List.append_assoc] at eq ⊢
    rw [eq]
  have stop : 200000 + (codes r.dir ++ name).length = 200000 + r.dir.length + name.length := by
    rw [List.length_append,codes,List.length_map,Nat.add_assoc]
  have built : At (suffixed s r files name).mem 200000 (codes (sibling r.dir name) ++ [0]) := by
    rw [bytes,At_append,stop]
    exact ⟨write_preserves (draft valid size) (.inl (Nat.le_of_eq stop)),write_at⟩
  refine SiblingName.through_at.mpr ⟨clean valid id,At_frame built ?_⟩
  intro i lo _
  rw [SiblingFile.before,Isa.upd,ite_eq_right (by omega)]
  exact controlsFrame _ (by omega) (by omega)

private theorem reject {m : RAM} (ptr : m 50001 = 200000)
    (words : HostPath.Through m 200000 q) (long : 4096 ≤ q.length) :
    HostPath.request m = none := by
  cases req : HostPath.request m with
  | none => rfl
  | some parts =>
    have valid := (HostPath.request_exact.mp req).2
    rw [ptr] at valid
    have short := valid.window.2.1
    rw [← words.unique valid.words] at short
    omega

private theorem call (left : s.regs R.left = (cursor files).left) (bound : s.regs R.bound = 2497152)
    (positive : (cursor files).left ≠ 0) (room : data (cursor files) name < 2497152 - 1) :
    Run afterLiteral (suffixed s r files name) B.before_202 (result s r files name) [] := by
  apply Run.silentThen (SiblingName.boundedFrom left bound positive room)
  iterate 5 refine Run.slot ?_
  exact Run.refl

private theorem noPass (zero : s.mem 50005 = 0) : Run B.after_202 s B.halt (store s 75 27) [] :=
  Run.slot (Run.yes (l := .halt) (decide_eq_true (show s.mem 50005 ≠ 1 by omega))
    ⟨trivial,show 50005 < 33554432 by decide⟩ trivial Run.refl)

/-- One mode-2 call, no nested packet, no dependence on a world entry. -/
theorem pathname (h : Held s q r files) (id : identifier name = true) (size : name.length ≤ 250)
    (room : data (cursor files) name < 2497152 - 1) (positive : (cursor files).left ≠ 0)
    (long : 4096 ≤ (sibling r.dir name).length) :
    ∃ t ev, Run afterLiteral (suffixed s r files name) B.halt t [ev] ∧
      Arguments (suffixed s r files name) t ∧
      GuardExit r name (cursor files).free (cursor files).left t [ev] := by
  let u := result s r files name
  have words := pathWords (s := s) (files := files) h.valid id size
  have bad := reject (m := before u.mem) rfl words long
  obtain ⟨reply,last,zero,kept⟩ := LongRead.reject (m := u.mem) rfl bad
  have header : HostPath.Header (before u.mem) := by
    refine ⟨show 1 ≤ 2 by decide,show 2 ≤ 5 by decide,?_,.inl rfl⟩
    change limit (cursor files) name ≤ 8388608
    unfold limit; omega
  have invoke := SiblingFile.handoff u reply
  have stop := noPass (s := serve u reply) zero
  refine ⟨_,event u.mem reply,(call h.left h.bound positive room).silentThen (invoke.thenSilent stop),
    ?_,.pathname size positive long last header rfl words rfl rfl rfl zero rfl⟩
  intro i cell
  unfold DriverWord at cell
  have caller : HostedFile.Caller i := by constructor <;> omega
  change Isa.upd reply 75 27 i = _
  rw [Isa.upd,ite_eq_right (by omega),kept i caller]
  exact controlsFrame _ (by omega) (by omega)

end GuardFailure
end FormLang.Stage2.HostedCompile.Resolve
