import FormLang.Stage2.ModuleGuestContract
import FormLang.Stage2.ModuleGuestRootCut
import FormLang.Stage2.ModuleGuestRootCopy

/-! Slot 16, `bootstrap/module.form`: from the first root row through
`imported`, and from a declared row through the jump to `header`. These
are concrete named paths. Machine lowering and native safety are separate
obligations, not assumed here. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {imp root : Cells} {src : Source} {s t u : St}

private theorem program_data (ok : ProgramRows imp root src) (input : RootInput imp root s)
    (found : Cut imp root src s t) :
    At t.mem (t.regs R.root) src.program ∧ 1048577 + src.program.length ≤ t.regs R.root := by
  have eq := ok.join
  have init : ∃ rest, root = src.program ++ rest := by
    by_cases no : src.locals = []
    · exact ⟨[],by rw [ok.raw no,List.append_nil]⟩
    by_cases empty : src.body = []
    · exact ⟨root,by simp [Source.program,empty]⟩
    rw [join_append empty (by simp [no])] at eq
    exact ⟨10 :: lines src.locals,eq.symm⟩
  obtain ⟨rest,parts⟩ := init
  have bytes := input.data
  rw [parts,List.append_assoc] at bytes
  rw [found.stable.root,input.rootPtr]
  have size := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.span).1).1).2
  rw [parts,List.length_append] at size
  exact ⟨At_frame (At_append.mp bytes).1 (fun a h _ => found.stable.frame a
    (by unfold rootBase at h; omega)),by unfold rootBase; omega⟩

private theorem imported (input : RootInput imp root s) (found : Cut imp root src s t)
    (sent : Published src t u) : ∃ v, RootDone imp root src s v := by
  let save := store u 5002 (u.regs R.line)
  let v := setReg (setReg save R.line (save.mem 5006)) R.mode 1
  have path : Run (B.imported.drop 2) u B.row v := .store (.assign (.assign (.jump .refl)))
  have wrote : Wrote u v 5002 [u.regs R.line] := .one rfl
  have base : u.mem 5006 = 8500000 := by
    rw [sent.wrote.frame _ (.inl (by decide)),found.stable.frame _ (by decide),input.base]
  refine ⟨v,found.run.trans (sent.run.trans path),
    wrote.keep sent.wrote.data (.inr (by rw [List.length_singleton]; decide)),
    sent.out,?_,rfl,base,?_,?_,?_,?_⟩
  · exact (sent.regs R.line (by decide) (by decide)).trans found.linePtr
  · exact (sent.regs R.names (by decide) (by decide)).trans found.stable.names
  · exact (sent.regs R.terms (by decide) (by decide)).trans found.stable.terms
  · exact (sent.regs R.heap (by decide) (by decide)).trans found.stable.heap
  · intro a seen ptr outside
    rw [wrote.frame a (by rw [List.length_singleton]; omega),sent.wrote.frame a outside,
      found.stable.frame a seen]

/-- Publication uses the physical cut and source bounds, not the contents
of a declaration that the guest has not yet read. -/
theorem publishCut (ok : ProgramRows imp root src) (input : RootInput imp root s)
    (found : Cut imp root src s t) : ∃ u, RootDone imp root src s u := by
  obtain ⟨bytes,sep⟩ := program_data ok input found
  obtain ⟨u,sent⟩ := publish bytes found.kind
    (by rw [found.stable.root,input.rootPtr,found.cut]) sep
  exact imported input found sent

/-- Program extraction preserves the exact source bytes and stores the
local resume pointer before switching to the imported declaration pass. -/
theorem run (ok : Parsed true imp root src) (input : RootInput imp root s) :
    ∃ t, RootDone imp root src s t := by
  obtain ⟨t,found⟩ := cut ok input
  exact publishCut (.ofParsed ok) input found

theorem api : RootAPI := ⟨run,header⟩

end FormLang.Stage2.ModuleGuest.Root
