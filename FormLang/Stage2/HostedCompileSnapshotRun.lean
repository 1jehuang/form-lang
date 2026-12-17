import FormLang.Stage2.HostedCompileSnapshotCopy

/-! The ordinary `.form` route from the first reply to `resolve`.
No directory oracle, reset event or assumptions on old scratch are
needed for this continuation. -/
namespace FormLang.Stage2.HostedCompile.RootCopy
open Artifact (codes)
open ProofInbox (Path Root)
open ProofJobs (Cells)
open ProofDriver (RAM write write_at write_out write_preserves)
open SelfHost SelfHost.Stage1
open Copy (moving)

variable {q : Path} {r : Root} {src : Cells} {s : St}

theorem Input.marked (input : Input q r src s) : s.regs R.ext ≠ 0 := by
  rw [input.ext,input.name]
  have := input.low
  omega

theorem Input.fits (input : Input q r src s) : ProofInbox.Fits [root r src] := by
  have := input.cap
  have := input.valid.size
  constructor
  · simp only [ProofImports.raw,root,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
  · change next r src < 2497152
    rw [next_eq]; omega

private theorem front {m : RAM} {p : Nat} {xs ys : Path} (words : HostPath.Through m p (xs ++ ys)) :
    At m p (codes xs) := by
  induction xs generalizing p with
  | nil => exact At_nil _ _
  | cons x xs ih =>
    rw [List.cons_append,HostPath.Through] at words
    exact At_cons.mpr ⟨words.1,ih words.2.2⟩

private def cleared (m : RAM) := Isa.upd (Isa.upd m 75 21) 12004 0

private def loaded (s : St) (src : Cells) := checking s src.length (3500000 + src.length)

private theorem start (input : Input q r src s) :
    Run B.root_loaded (loaded s src) B.stem_copy
      (moving (loaded s src) (cleared s.mem) (s.regs R.name) 400000) [] :=
  Run.slot (Run.no (decide_eq_false input.marked) trivial trivial
    (Run.assign trivial (Run.assign trivial (Run.label Run.refl))))

/-- Use the basename offset in the returned pathname. Neither the directory
nor the `.form` suffix is included, even if either also contains dots. -/
private theorem stemPath (input : Input q r src s) :
    Run B.root_loaded (loaded s src) B.body_copy
      (moving (loaded s src) (write (cleared s.mem) 400000 (codes r.stem ++ [0]))
        3500000 (400000 + r.stem.length + 1)) [] := by
  have words := input.words
  rw [input.valid.raw] at words
  have stem : At s.mem (s.regs R.name) (codes r.stem) := by
    rw [input.name]
    exact front (HostPath.Through.suffix (front := r.dir) words)
  have low : 100000 ≤ s.regs R.name := by rw [input.name]; have := input.low; omega
  have data : At (cleared s.mem) (s.regs R.name) (codes r.stem) :=
    At_upd_out (At_upd_out stem (.inl (by omega))) (.inl (by omega))
  have span : s.regs R.name + r.stem.length ≤ s.regs R.path + q.length := by
    rw [input.name,input.valid.raw,List.length_append,List.length_append]; omega
  have len : (codes r.stem).length = r.stem.length := List.length_map _
  have more : codes r.stem ≠ [] := by
    rw [← List.length_pos_iff,len]; exact List.length_pos_iff.mpr input.valid.nonempty
  have sep := input.apart
  rw [next_eq] at sep
  have endPtr : s.regs R.name + (codes r.stem).length = (loaded s src).regs R.ext := by
    rw [len]; exact input.ext.symm
  have hi := input.high
  have size := input.valid.size
  have name := input.name
  have loop := Copy.stem data more endPtr (by omega) (by omega) (by omega)
  rw [len] at loop
  exact (start input).thenSilent loop

private theorem fields (m : RAM) (r : Root) (src : Cells) :
    write m 400000 (payload r src) =
    write (write m 400000 (codes r.stem ++ [0])) (400000 + r.stem.length + 1) (src ++ [0]) := by
  have eq : payload r src = (codes r.stem ++ [0]) ++ (src ++ [0]) := by
    rw [payload_eq,List.append_assoc]; rfl
  rw [eq,Copy.write_append,List.length_append,List.length_singleton,codes,List.length_map,Nat.add_assoc]

def result (r : Root) (src : Cells) (s : St) :=
  let m := write (cleared s.mem) 400000 (payload r src)
  setReg (moving (loaded s src) m (3500000 + src.length) (next r src))
    R.left (s.regs R.budget - src.length)

theorem path (input : Input q r src s) : Run B.after_80 s B.resolve (result r src s) [] := by
  have size := input.valid.size
  have cap := input.cap
  have bytes : At (write (cleared s.mem) 400000 (codes r.stem ++ [0])) 3500000 src := by
    apply write_preserves _ (.inr ?_)
    · exact At_upd_out (At_upd_out input.data (.inl (by decide))) (.inl (by decide))
    · rw [List.length_append,List.length_singleton,codes,List.length_map]; omega
  rw [result,fields,next_eq]
  apply Run.silentThen ((validate input).thenSilent (stemPath input))
  exact Copy.body bytes input.nonempty rfl input.cap (by omega) (by omega)

private theorem frame (r : Root) (src : Cells) (s : St) (a : Nat) (diag : a ≠ 75)
    (num : a ≠ 12004) (off : a < 400000 ∨ next r src ≤ a) : (result r src s).mem a = s.mem a := by
  change write (cleared s.mem) 400000 (payload r src) a = _
  rw [write_out (w := payload r src) off]
  exact (ite_eq_right num).trans (ite_eq_right diag)

private theorem preserve (input : Input q r src s) :
    HostPath.Through (result r src s).mem (s.regs R.path) q := by
  obtain ⟨clean,words⟩ := HostPath.through_exact.mp input.words
  refine HostPath.through_exact.mpr ⟨clean,(HostedFile.cells_eq ?_).trans words⟩
  intro a hi
  have := input.low
  have := input.apart
  exact frame _ _ _ _ (by omega) (by omega) (by omega)

theorem copied (input : Input q r src s) : Copied q r src s (result r src s) := by
  have room : next r src < 2497152 := input.fits.room
  refine ⟨write_at,rfl,frame r src s,?_,?_,?_,?_,?_,preserve input,rfl,input.name,input.ext,
    input.marked,input.kind,input.base,input.serial,input.budget,input.bound,input.image,rfl,rfl,rfl,?_,?_,?_⟩
  · exact (write_out (.inl (by decide : 75 < 400000))).trans rfl
  · exact (write_out (.inl (by decide : 12004 < 400000))).trans rfl
  · exact (frame _ _ _ _ (by decide) (by decide) (.inl (by decide))).trans input.pass
  · exact (frame _ _ _ _ (by decide) (by decide) (.inl (by decide))).trans input.actual
  · apply At_frame input.data
    intro a lo _
    exact frame r src s a (by omega) (by omega) (.inr (by omega))
  · exact congrArg (· - src.length) input.budget
  · change next r src < s.regs R.bound
    rw [input.bound]; exact room
  · intro a hn hp hf hl
    simp only [result,moving,loaded,checking,counted,setReg,serve,store,HostPort.setReg,
      HostPort.serve,HostPort.store,hl,hp,hf,hn,ite_false]

theorem run (input : Input q r src s) : ∃ t, Run B.after_80 s B.resolve t [] ∧ Copied q r src s t :=
  ⟨result r src s,path input,copied input⟩

end FormLang.Stage2.HostedCompile.RootCopy
