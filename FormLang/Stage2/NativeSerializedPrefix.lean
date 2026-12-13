import FormLang.Stage2.NativeValidatedPrefix
import FormLang.Stage2.FrontSafe

/-! The successful validator branch enters the production frontend. Stop before
its guard, with the exact serialization and end cursor available to stage 1. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Front SelfHost Backend.Rv64 NativeBootStub

def frontPC := validatedPC + ((compile SysCompiler.failureStmt).length + 2)
def serializedPC := frontPC + (compile front).length

private theorem accept_at : CodeAt seedCode validatedPC
    (compile (.ifz 23 pipeline SysCompiler.failureStmt)) := by
  have eq : seedCode = compile (Sys.gen Validated.check) ++
      (compile (.ifz 23 pipeline SysCompiler.failureStmt) ++ compile (guarded body)) := by
    rw [seedCode,split_program,compile,compile]
  rw [eq]
  have h := (codeAt_self _).right.left (C := compile (Sys.gen Validated.check) ++
      (compile (.ifz 23 pipeline SysCompiler.failureStmt) ++ compile (guarded body)))
  rw [Int.zero_add] at h
  exact h

private theorem enter {C : List Instr} {pc : Nat} {a b : Stmt} {s : MSt}
    (atIf : CodeAt C pc (compile (.ifz 23 a b))) (zero : s.regs 23 = 0) :
    CodeAt C (↑(pc + ((compile b).length + 2) : Nat)) (compile a) ∧
    ∃ c n, SRun C Resource.memoryEnd pc s (↑(pc + ((compile b).length + 2) : Nat)) s c n := by
  rw [compile] at atIf
  constructor
  · simpa [Nat.add_comm 1, Nat.add_assoc] using atIf.right
  · refine ⟨_,_,.step atIf.left.left.left.one (c := brC) ?_ trivial .refl⟩
    simp [stepI,zero]

theorem serialized_safe {cs s p} (input : Loaded cs s) (small : ∀ v ∈ cs, v < 2^32)
    (hp : parse cs = some p) (fit : Validated.WordsFit cs) :
    ∃ t c n, SRun seedCode Resource.memoryEnd 0 s serializedPC t c n ∧
      At t.mem IN (ser p) ∧ t.regs 2 = IN + (ser p).length ∧
      (ReachableSafe seedCode Resource.memoryEnd 0 s ↔
       ReachableSafe seedCode Resource.memoryEnd serializedPC t) := by
  obtain ⟨u,_,_,check,mem,status,_⟩ := validator_safe input small
  obtain ⟨pipe,_,_,branch⟩ := enter accept_at (status.mpr ⟨by rw [hp]; rfl, fit⟩)
  obtain ⟨t,run,ast,cursor⟩ := FrontSafe.front_safe hp fit input.1 small input.2.1 u
    (by rw [mem]; exact input.2.2)
  rw [pipeline_code,compile,compile] at pipe
  obtain ⟨_,_,linked⟩ := run.link pipe.left.left
  have trace := SafeLink.append check (SafeLink.append branch linked)
  rw [serializedPC,Int.natCast_add,frontPC]
  exact ⟨t,_,_,trace,ast,cursor,safe_suffix_iff trace⟩

/-- The booted, decoded image serializes its own program without a safety
certificate or a bound on the number of execution steps. -/
theorem machine_serialized (counter : Nat) :
    ∃ img bootCode P t s c n v,
      image seedCode = .ok img ∧ bootWords (elf img).data.toList = some bootCode ∧
      decodePayload (elf img).data.toList = some P ∧
      run bootCode (reset (cold selfText) counter) = some t ∧
      NativeBootStub.Ready (cold selfText) t ∧
      SRun seedCode Resource.memoryEnd 0 (initialForm selfText) serializedPC s c n ∧
      RSteps P 0 t.cpu (start seedCode serializedPC) v n ∧
      Rel GP_VA Resource.memoryEnd s v ∧ v.rd (5+2) = IN + (ser program).length ∧
      At (targetMemory GP_VA v) IN (ser program) ∧
      (ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText) ↔
       ReachableSafe seedCode Resource.memoryEnd serializedPC s) := by
  have input : Loaded selfText (initialForm selfText) :=
    ⟨source_nul_free,source_length,initial_text selfText⟩
  have small : ∀ v ∈ selfText, v < 2^32 := by
    intro x hx
    obtain ⟨ch,_,rfl⟩ := List.mem_map.mp hx
    exact ch.val.toBitVec.isLt
  have hp : parse selfText = some program := source_parse
  obtain ⟨s,c,n,trace,ast,cursor,suffix⟩ := serialized_safe input small hp source_words
  obtain ⟨P,ok,len,words⟩ := seed_lowered
  obtain ⟨v,exec,rel,_,_⟩ := sim ok trace _ (by decide) (Int.natCast_nonneg _) self_initial_rel
  have he := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  have size : P.length * 4 ≤ 0xec000 := by rw [len]; decide
  obtain ⟨t,booted,ready⟩ := boot_correct (cold selfText) counter
  refine ⟨_,_,_,t,s,c,n,v,he,reload_boot P size,decode_image ok size,booted,ready,
    trace,?_,rel,(rel.reg 2 (by decide)).trans cursor,?_,suffix⟩
  · rw [ready.entry]
    rw [Int.toNat_natCast] at exec
    exact decoded_steps exec
  · intro i hi
    have bound := (Resource.layout hp source_length).input
    exact (rel.mem _ (Nat.lt_trans (Nat.add_lt_add_left hi IN)
      (Nat.lt_trans bound (by decide : OUT - 1 < Resource.memoryEnd)))).trans (ast i hi)

end FormLang.Stage2.NativeBootstrap
