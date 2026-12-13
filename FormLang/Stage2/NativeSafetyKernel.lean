import FormLang.Stage2.NativeSafeRun

/-! A kernel-checked prefix of cold self-compilation. Factor out the printed
validator initialization to avoid reducing the whole source just to perform
the first few reads. All other cells still use the exact initial memory.
The finite computation checks only executed branches. Soundness, suffix
composition and transfer to RV64 do not depend on the chosen prefix size.
This does not certify the remaining run. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64

private def safeStep (N : Nat) (i : Instr) (s : MSt) : Decidable (Safe N i s) := by
  cases i with
  | basic b => cases b <;> unfold Safe <;> infer_instance
  | _ => unfold Safe; infer_instance

/-- Unlike a halting certificate this requires exactly `fuel` successful steps. -/
def checkPrefix (C : List Instr) (N : Nat) : Nat → Int → MSt → Bool
  | 0, _, _ => true
  | fuel + 1, pc, s =>
    match fetch C pc with
    | none => false
    | some i =>
      let next := stepI i pc s
      @decide _ (safeStep N i s) && checkPrefix C N fuel next.1 next.2.1

private def header := (("S\n" ++ "S\n") ++ toText Validated.Program.init.stmt).toList.map Char.toNat
private def withHeader (m : Nat → Nat) : MSt :=
  ⟨fun _ => 0, fun a => if Front.TXT ≤ a then header[a-Front.TXT]?.getD (m a) else m a⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
private theorem checked_header :
    checkPrefix seedCode Resource.memoryEnd 512 0 (withHeader (initialForm selfText).mem) = true := by
  rw [seedCode, split_program, Validated.check_gen]
  decide +kernel

private theorem source_header : ∃ tail, selfText = header ++ tail := by
  have h' (a b c : Stmt) : ∃ t, toText (.seq (.seq a b) c) ++ "\n" =
      (("S\n" ++ "S\n") ++ toText a) ++ t := by
    refine ⟨"\n" ++ toText b ++ "\n" ++ toText c ++ "\n", ?_⟩
    have sid (s : String) : toString s = s := rfl
    simp only [toText, sid, String.append_assoc]
  unfold selfText source
  rw [split_program, Validated.check_gen]
  obtain ⟨tail, ht⟩ := h' Validated.Program.init.stmt
    (Validated.Program.seq (Validated.Program.loop 3 (Validated.Program.seq
      Validated.Program.character Validated.Program.advance)) Validated.Program.finish).stmt
    (.seq (.ifz 23 pipeline SysCompiler.failureStmt) (guarded body))
  refine ⟨tail.toList.map Char.toNat, ?_⟩
  unfold header
  rw [← List.map_append, ← String.toList_append, ← ht]
  rfl

private theorem restore : withHeader (initialForm selfText).mem = initialForm selfText := by
  have input := (SelfHost.Stage1.At_append.mp (initial_text selfText)).1
  obtain ⟨tail, ht⟩ := source_header
  have read : SelfHost.At (initialForm selfText).mem Front.TXT header := by
    refine ((SelfHost.Stage1.At_append (ys := tail)).mp ?_).1
    rw [← ht]; exact input
  unfold withHeader
  refine congrArg (a₂ := (initialForm selfText).mem) (MSt.mk (fun _ => 0)) ?_
  generalize (initialForm selfText).mem = m at read ⊢
  funext a
  split
  · rename_i ge
    by_cases h : a - Front.TXT < header.length
    · rw [List.getElem?_eq_getElem h, Option.getD_some, ← read _ h, Nat.add_sub_of_le ge]
    · rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl

theorem checkPrefix_run {C N fuel pc s} (h : checkPrefix C N fuel pc s = true) :
    ∃ b t c n, SRun C N pc s b t c n ∧ c.get .instr = fuel := by
  induction fuel generalizing pc s with
  | zero => exact ⟨_, _, _, _, .refl, rfl⟩
  | succ fuel ih =>
    rw [checkPrefix] at h
    cases hf : fetch C pc with
    | none => simp [hf] at h
    | some i =>
      rw [hf] at h
      letI := safeStep N i s
      obtain ⟨safe, rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨b,t,c,n,run,count⟩ := ih rest
      refine ⟨b,t,_,_,.step hf rfl (of_decide_eq_true safe) run, ?_⟩
      rw [Cost.add_get, count, Nat.add_comm]
      exact congrArg (fuel + ·) (stepI_instr i pc s)

/-- Safety of a deterministic prefix leaves exactly the safety of its suffix. -/
theorem safe_suffix_iff {C N a s b t c n} (h : SRun C N a s b t c n) :
    ReachableSafe C N a s ↔ ReachableSafe C N b t := by
  constructor
  · intro safe pc u cost i path hi
    exact safe (h.toSteps.trans path) hi
  · induction h with
    | refl => exact id
    | step hf hs safe _ ih =>
      intro tail pc u cost i path hi
      cases path with
      | refl =>
        cases Option.some.inj (hf.symm.trans hi)
        exact safe
      | step hf' hs' path' =>
        cases Option.some.inj (hf.symm.trans hf')
        cases hs.symm.trans hs'
        exact ih tail path' hi

/-- Exactly 512 Form steps, with the remaining safety condition isolated. -/
theorem cold_safe_prefix :
    ∃ pc s c n, SRun seedCode Resource.memoryEnd 0 (initialForm selfText) pc s c n ∧
      c.get .instr = 512 ∧ (ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText) ↔
        ReachableSafe seedCode Resource.memoryEnd pc s) := by
  have h := checked_header
  rw [restore] at h
  obtain ⟨pc,s,c,n,run,count⟩ := checkPrefix_run h
  exact ⟨pc,s,c,n,run,count,safe_suffix_iff run⟩

/-- The real lowered seed executes the corresponding RV64 prefix, starting
from the cold target state, without any dynamic safety hypothesis. -/
theorem cold_target_prefix :
    ∃ P pc s c n v, lowerA seedCode = .ok P ∧
      SRun seedCode Resource.memoryEnd 0 (initialForm selfText) pc s c n ∧
      c.get .instr = 512 ∧
      RSteps P 0 (initialTarget selfText) (start seedCode pc.toNat) v n ∧
      Rel GP_VA Resource.memoryEnd s v := by
  obtain ⟨P,ok,_,_⟩ := seed_lowered
  obtain ⟨pc,s,c,n,run,count,_⟩ := cold_safe_prefix
  obtain ⟨v,steps,rel,_,_⟩ := sim ok run _ (by decide) (Int.natCast_nonneg _) self_initial_rel
  exact ⟨P,pc,s,c,n,v,ok,run,count,steps,rel⟩

end FormLang.Stage2.NativeBootstrap
