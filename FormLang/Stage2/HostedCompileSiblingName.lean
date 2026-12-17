import FormLang.Stage2.HostedCompileSiblingNameLiteral

/-! The successful sibling request in slot 23, lines 143-201. `prepare`
ends immediately before the line 202 port store. It makes no assumption
about the file's existence, contents, or the service that may follow. -/
namespace FormLang.Stage2.HostedCompile.SiblingName
open SelfHost SelfHost.Stage1
open Artifact (codes)
open ProofInbox (Path Root cursor data limit sibling suffix identifier_codes)
open ProofDriver (write write_at write_preserves write_out)
open ProofImports (File)
open ProofJobs (Cells)

variable {s : St} {q : Path} {r : Root} {fs : List File} {name : Cells}

private def controls (t : St) : St :=
  let u := store (store t 50000 2) 50001 200000
  store (store (store u 50002 (t.regs R.free)) 50003 (t.regs R.limit)) 50004 1

def result (s : St) (r : Root) (fs : List File) (name : Cells) : St :=
  controls (setReg (store (suffixed s r fs name) 75 22) R.limit (limit (cursor fs) name))

theorem run (h : Input s q r fs name) : Run B.request s B.before_202 (result s r fs name) [] := by
  apply Run.silentThen (bounded h)
  iterate 5 refine Run.slot ?_
  exact Run.refl

private theorem control_frame (s : St) (n i : Nat) (diag : i ≠ 75) (off : i < 50000 ∨ 50005 ≤ i) :
    (controls (setReg (store s 75 22) R.limit n)).mem i = s.mem i := by
  simp only [controls,store,HostPort.store,setReg,HostPort.setReg,Isa.upd]
  repeat rw [ite_eq_right (by omega)]

private theorem keep {p : Nat} {xs : Cells} (lo : 200000 ≤ p)
    (written : At (suffixed s r fs name).mem p xs) : At (result s r fs name).mem p xs := by
  apply At_frame written
  intro i hi _
  exact control_frame _ _ i (by omega) (by omega)

private theorem span (h : Input s q r fs name) :
    200000 + r.dir.length + name.length + (codes suffix ++ [0]).length ≤ 204096 := by
  have := h.short
  rw [List.length_append,List.length_singleton,codes,List.length_map]; omega

private theorem frame (h : Input s q r fs name) (i : Nat) (diag : i ≠ 75)
    (off : i < 50000 ∨ 50005 ≤ i) (path : i < 200000 ∨ 204096 ≤ i)
    (record : i < (cursor fs).free ∨ data (cursor fs) name ≤ i) :
    (result s r fs name).mem i = s.mem i := by
  refine (control_frame _ _ i diag off).trans ?_
  change write (entered s r fs name).mem (200000 + r.dir.length + name.length)
    (codes suffix ++ [0]) i = _
  have := span h
  rw [write_out (by omega)]
  exact entered_frame h i diag path record

private theorem record (h : Input s q r fs name) :
    At (result s r fs name).mem (cursor fs).free (name ++ [0]) := by
  have lo := free_low fs
  have := span h
  have stem : At (identified s r fs name).mem (cursor fs).free name := write_at
  have nul : At (entered s r fs name).mem (cursor fs).free (name ++ [0]) := At_snoc stem 0
  apply keep (by omega)
  exact write_preserves nul (.inr (show 200000 + r.dir.length + name.length +
    (codes suffix ++ [0]).length ≤ (cursor fs).free by omega))

private theorem draft (h : Input s q r fs name) :
    At (entered s r fs name).mem 200000 (codes r.dir ++ name) := by
  let m := write (found s r).mem (200000 + r.dir.length) name
  have len : (codes r.dir).length = r.dir.length := List.length_map _
  have dir : At (found s r).mem 200000 (codes r.dir) := write_at
  have path : At m 200000 (codes r.dir ++ name) := by
    rw [At_append,len]
    exact ⟨write_preserves dir (.inl (by omega)),write_at⟩
  have sep : 200000 + (codes r.dir ++ name).length ≤ (cursor fs).free := by
    have := h.short
    have := free_low fs
    rw [List.length_append,len]; omega
  have copied : At (identified s r fs name).mem 200000 (codes r.dir ++ name) :=
    write_preserves path (.inl sep)
  exact At_upd_out copied (.inr (show 200000 + (codes r.dir ++ name).length ≤
    (cursor fs).free + name.length by omega))

private theorem words (h : Input s q r fs name) :
    HostPath.Through (result s r fs name).mem 200000 (sibling r.dir name) := by
  have bytes : codes (sibling r.dir name) ++ [0] =
      (codes r.dir ++ name) ++ (codes suffix ++ [0]) := by
    have id := identifier_codes h.request.id
    simp only [sibling,codes,List.map_append,List.append_assoc] at id ⊢
    rw [id]
  have stop : 200000 + (codes r.dir ++ name).length = 200000 + r.dir.length + name.length := by
    rw [List.length_append,codes,List.length_map,Nat.add_assoc]
  refine through_at.mpr ⟨h.request.clean h.valid,keep (Nat.le_refl _) ?_⟩
  rw [bytes,At_append,stop]
  exact ⟨write_preserves (draft h) (.inl (Nat.le_of_eq stop)),write_at⟩

theorem prepared (h : Input s q r fs name) : Prepared s (result s r fs name) r fs name := by
  refine ⟨record h,words h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,frame h⟩
  intro i ha hf hq hp hs hc hl
  simp only [result,controls,suffixed,entered,identified,copying,found,moving,store,serve,setReg,
    HostPort.store,HostPort.serve,HostPort.setReg,ha,hf,hq,hp,hs,hc,hl,ite_false]

/-- One validated name, both NULs, the diagnostic, and the five actual
mode-2 controls. No event has been issued and no body has been copied. -/
theorem prepare (h : Input s q r fs name) :
    ∃ t, Run B.request s B.before_202 t [] ∧ Prepared s t r fs name :=
  ⟨result s r fs name,run h,prepared h⟩

end FormLang.Stage2.HostedCompile.SiblingName
