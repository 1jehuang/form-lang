import FormLang.Stage2.ModuleGuestDecideRootRow
import FormLang.Stage2.ModuleGuestDecideRootSys
import FormLang.Stage2.ModuleGuestRoot

/-! Decide the shipped root pass before parsing either set of declarations.
The first declaration keyword ends the program. Its row and every following
row are retained verbatim for the later local pass. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {imp root : Cells} {src : Source} {s t : St}

/-- If byte validation succeeded but the program check did not, the cut
is nonempty and the seen flag is still zero. These are exactly the two
branches leading from `program` to `invalid`. -/
private theorem blank (input : RootInput imp root s) (out : CutAt B.program imp root src s t)
    (valid : src.language ≠ 2 → SysChars src.program) (bad : src.programOK ≠ true) :
    Blocked B.row s := by
  have ne : src.program ≠ [] := fun nil =>
    bad (programOK_iff.mpr ⟨valid,fun h => False.elim (h nil)⟩)
  have nonempty : t.regs R.cut ≠ t.regs R.root := by
    rw [out.cut,out.stable.root,input.rootPtr]
    have := List.length_pos_iff.mpr ne
    omega
  have zero : t.mem 5001 = 0 := Decidable.byContradiction fun nz =>
    bad (programOK_iff.mpr ⟨valid,fun _ => out.seen.mp nz⟩)
  have path : Run B.program t B.invalid t :=
    .no (decide_eq_false nonempty) (.yes (decide_eq_true zero) .refl)
  exact Blocked.invalid.before (out.run.trans path)
    (out.stable.frame _ (by decide)) (out.stable.frame _ (by decide))

private theorem decideRows (ok : ProgramRows imp root src) (input : RootInput imp root s) :
    Blocked B.row s ∨ (src.programOK = true ∧ ∃ t, RootDone imp root src s t) := by
  by_cases valid : src.language ≠ 2 → SysChars src.program
  · obtain ⟨t,out⟩ := reachProgram ok input valid
    by_cases good : src.programOK = true
    · exact .inr ⟨good,publishCut ok input (out.accept input good)⟩
    exact .inl (blank input out valid good)
  have notNamed : src.language ≠ 2 := fun h => valid (fun diff => False.elim (diff h))
  have lang : select s (src.body.headD []) ≠ 2 := by
    simpa [select,input.line,input.rootPtr,input.kind,Source.language] using notNamed
  exact .inl (badWalk (ok.data input) ok.clean ok.ordinaryRows
    (by rw [input.line]; unfold rootBase; omega) (by rw [input.rootPtr,input.line]; exact Nat.le_refl _)
    input.mode lang (fun chars => valid (fun _ => chars)))

/-- The root pass needs only the guarded byte spans. The placeholder local
records encode the raw line layout, not successful declaration parses. -/
theorem decideProgram (input : RootInput imp root s) (span : spanOK true imp root = true) :
    let body := (rows root).takeWhile ordinary
    let tail := (rows root).dropWhile ordinary
    let src : Source := ⟨body,[],tail.map (fun l => Decl.mk [] l .term)⟩
    Blocked B.row s ∨ (src.programOK = true ∧ ∃ t, RootDone imp root src s t) := by
  intro body tail src
  have suffix : src.locals.map Decl.line = tail := by simp [src,List.map_map,Function.comp_def]
  refine decideRows ⟨span,?_,List.all_eq_true.mp List.all_takeWhile,?_⟩ input
  · rw [suffix]; exact List.takeWhile_append_dropWhile.symm
  · intro d ds h
    have first : (rows root).dropWhile ordinary = d.line :: ds.map Decl.line := by
      change tail = _
      rw [←suffix,h]; rfl
    have stop := List.head?_dropWhile_not ordinary (rows root)
    rw [first] at stop
    simpa [ordinary] using stop

end FormLang.Stage2.ModuleGuest.Root
