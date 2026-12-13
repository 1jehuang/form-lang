import FormLang.Stage2.ValidatedLexer

/-! Totality and reference-parser agreement for the read-only Sys check on
NUL-terminated text. No syntax, well-formedness or output-space hypothesis
is needed. NUL is the end marker, not a character of the input. -/
namespace FormLang.Stage2.Validated
open Isa Front SelfHost SelfHost.Stage1 Program

private theorem eof (q : Q) (a : Option Nat) (small : a.getD 0 < 2^64) :
    Good q a [] ↔ pending q a = .args 0 0 := by
  cases a <;> simp [Good,Fits,lexGo,accept,pending] at small ⊢ <;> exact fun _ => small

private def complete := branch 6 (branch 7 nop fail) fail

private theorem complete_spec (s : MSt) (q : Q) (h : Rep s q) :
    let t := lrun complete.stmt s
    t.mem = s.mem ∧ (t.regs 23 = 0 ↔ q = .args 0 0) := by
  simp [complete,branch,nop,fail,Program.li,Stmt.skip,lrun,execB]
  split
  · split <;> cases q <;> simp [Rep] at h ⊢ <;> grind
  · cases q <;> simp [Rep] at h ⊢ <;> grind

private theorem finish_spec (s : MSt) (q : Q) (a : Option Nat) (d : Data s q a) (ok : q ≠ .bad) :
    let t := lrun finish.stmt s
    t.mem = s.mem ∧ (t.regs 23 = 0 ↔ Good q a []) := by
  have eq : lrun finish.stmt s = lrun complete.stmt (lrun Program.flush.stmt s) := by
    simp only [finish,complete,branch,Program.seq,lrun,ite_eq_left (d.rep.status.mpr ok)]
  have h := flush_spec s q a d ok
  dsimp only at h ⊢
  rw [eq,eof _ _ d.small]
  generalize lrun Program.flush.stmt s = u at h ⊢
  obtain ⟨mem,status⟩ := complete_spec u _ h.2.2.2.rep
  exact ⟨mem.trans h.1,status⟩

private def scan := Stmt.whilenz 3 (.seq character.stmt advance.stmt)

private instance (q : Q) : Decidable (q = .bad) := by
  cases q <;> first | exact isTrue rfl | exact isFalse (by simp)

private theorem step (s : MSt) (q : Q) (a : Option Nat) (cs : List Nat)
    (d : Data s q a) (ok : q ≠ .bad) :
    Runs (.seq character.stmt advance.stmt) s fun t => t.mem = s.mem ∧ ∃ r b,
      Data t r b ∧ (Good q a (s.regs 3 :: cs) ↔ Good r b cs) ∧
      (if r = .bad then t.regs 3 = 0 else
        t.regs 1 = s.regs 1 + 1 ∧ t.regs 3 = t.mem (t.regs 1)) := by
  apply Runs.lf (by simp only [LoopFree,free_character,Bool.true_and]; rfl)
  rw [lrun]
  have h := character_spec s q a cs d ok
  generalize lrun character.stmt s = u at h ⊢
  obtain ⟨hm,hp,r,b,du,he⟩ := h
  by_cases hr : r = .bad
  · have z : u.regs 23 ≠ 0 := fun e => du.rep.status.mp e hr
    simp only [advance,branch,lrun,ite_eq_right z]
    exact ⟨hm,r,b,⟨du.rep.frame rfl rfl rfl rfl rfl rfl rfl,du.zero,du.one,du.value,du.flag,du.small⟩,
      he,by rw [ite_eq_left hr]; rfl⟩
  · simp only [advance,branch,lrun,ite_eq_left (du.rep.status.mpr hr)]
    refine ⟨hm,r,b,⟨du.rep.frame rfl rfl rfl rfl rfl rfl rfl,du.zero,du.one,du.value,du.flag,du.small⟩,he,?_⟩
    rw [ite_eq_right hr]
    exact ⟨by change u.regs 1 + u.regs 8 = _; rw [hp,du.one],rfl⟩

private theorem loop_spec (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0) (s : MSt) (q : Q) (a : Option Nat)
    (d : Data s q a) (ok : q ≠ .bad) (input : At s.mem (s.regs 1) (cs ++ [0]))
    (loaded : s.regs 3 = s.mem (s.regs 1)) :
    Runs scan s fun u => let t := lrun finish.stmt u
      t.mem = s.mem ∧ (t.regs 23 = 0 ↔ Good q a cs) := by
  induction cs generalizing s q a with
  | nil =>
    have zero := loaded.trans (At_cons.mp input).1
    exact ⟨s,_,.w_z zero,finish_spec s q a d ok⟩
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp input
    have read := loaded.trans head
    have nz : s.regs 3 ≠ 0 := read ▸ hz c (by simp)
    obtain ⟨t,_,ev,hm,r,b,dt,he,next⟩ := step s q a cs d ok
    rw [read] at he
    by_cases hr : r = .bad
    · rw [ite_eq_left hr] at next
      have z : t.regs 23 ≠ 0 := fun e => dt.rep.status.mp e hr
      have eq : lrun finish.stmt t = t := by
        simp only [finish,branch,lrun,ite_eq_right z,nop,Stmt.skip]
      refine ⟨t,_,.w_nz nz ev (.w_z next),?_⟩
      dsimp only
      rw [eq,he,hr]; simp [hm,z,Good]
    · rw [ite_eq_right hr] at next
      obtain ⟨u,_,ev',mem,status⟩ := ih (fun x h => hz x (by simp [h])) t r b dt hr
        (by rw [hm,next.1]; exact tail) next.2
      exact ⟨u,_,.w_nz nz ev ev',mem.trans hm,status.trans he.symm⟩

private theorem free_finish : LoopFree finish.stmt = true := by
  simp [finish,Program.seq,branch,nop,fail,Program.li,Stmt.skip,LoopFree,free_flush]

/-- All terminated texts, including malformed prefixes, trailing tokens,
noncanonical raw assembly and overflowing numerals. The text bound matches
that of the production compiler, but the checker itself never writes. -/
theorem check_spec (cs : List Nat) (hz : ∀ c ∈ cs, c ≠ 0) (st : MSt)
    (hin : At st.mem TXT (cs ++ [0])) (_hlen : TXT + cs.length < IN) :
    Runs (Sys.gen check) st fun out => out.mem = st.mem ∧
      (out.regs 23 = 0 ↔ (parse cs).isSome = true ∧ WordsFit cs) := by
  rw [check_gen]
  let s := lrun init.stmt st
  have d : Data s (.args 1 0) none := ⟨⟨rfl,rfl,rfl,by decide⟩,rfl,rfl,rfl,rfl,by decide⟩
  obtain ⟨_,start⟩ := lrun_runs init.stmt rfl st
  obtain ⟨u,_,run,mem,status⟩ := loop_spec cs hz s _ _ d (by simp) hin rfl
  obtain ⟨_,endRun⟩ := lrun_runs finish.stmt free_finish u
  rw [← accept_parse]
  exact ⟨_,_,.seq start (.seq run endRun),mem,status⟩
end FormLang.Stage2.Validated
