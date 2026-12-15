import FormLang.Stage2.NativeReadback
import FormLang.Stage2.NativePublication
import FormLang.Stage2.NativeElfCells

/-! Discharge the adapter's three guards from the actual guest execution.
The staged bytes and rename outcome remain inputs, not success hypotheses. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost Backend.Rv64 NativePublication

def Commit (m : Nat → Nat) (size : Nat) (bs : Artifact.Bytes) :=
  ∀ prior stage r, finish m size prior stage r =
    if stage = some bs ∧ r then (true, some bs) else (false, prior)

private theorem checked {C xs t} (ok : lowerA C = .ok xs) (pub : Published xs t)
    (pkg : PackageRun xs t) : elfOK t.mem ∧ narrowOK t.mem := by
  obtain ⟨s,alloc,c,hr,hn,hm,input,run⟩ := pkg
  have fits : ∀ w ∈ xs.map RInstr.encode, w < 2^32 := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    exact NativeWordBounds.lowerA_bound ok i hi
  have cells := NativeElf.cells_fit s alloc _ hr hn hm input fits run
  rw [List.length_map] at hn hm hr
  constructor
  · unfold elfOK; rw [pub.1]; omega
  · unfold narrowOK words count; rw [pub.1,← hr]; exact cells

theorem commit_recorded {cs s p xs} (input : Loaded cs s) (hp : Front.parse cs = some p)
    (fit : Validated.WordsFit cs) (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) :
    ∃ u c, FetchRun s seedCode.length u c ∧ Published xs u ∧ Recorded (compile p) u.mem ∧
      Commit u.mem cs.length (compilerImage xs).data.toList := by
  obtain ⟨u,c,run,pub,form,pkg⟩ := compile_to input hp fit (body_recorded ok size)
  obtain ⟨elf,words⟩ := checked ok pub pkg
  have valid : formOK u.mem cs.length := by
    have bound := (Resource.parse_bounds hp).2.1
    unfold formOK; rw [form.cursor]; omega
  exact ⟨u,c,run,pub,form,finish_image valid elf words pub.2⟩

theorem commit_elf {cs s p xs} (input : Loaded cs s) (hp : Front.parse cs = some p)
    (fit : Validated.WordsFit cs) (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) :
    ∃ u c, FetchRun s seedCode.length u c ∧ Published xs u ∧
      Commit u.mem cs.length (compilerImage xs).data.toList := by
  obtain ⟨u,c,run,pub,_,commit⟩ := commit_recorded input hp fit ok size
  exact ⟨u,c,run,pub,commit⟩

/-- In the concrete entry model every cursor and every cell passes the host
checks. The only success conditions left in `Commit` are staging and rename. -/
theorem cold_commit (safe : ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText)) :
    ∃ P n v, lowerA seedCode = .ok P ∧ P.length = 5555 ∧
      RSteps P 0 (initialTarget selfText) 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      output (targetMemory GP_VA v) = (compilerImage P).data.toList ∧
      Commit (targetMemory GP_VA v) selfText.length (compilerImage P).data.toList := by
  obtain ⟨P,ok,len,_⟩ := seed_lowered
  have input : Loaded selfText (initialForm selfText) :=
    ⟨source_nul_free,source_length,initial_text _⟩
  obtain ⟨u,c,run,pub,commit⟩ := commit_elf (p := program) input source_parse source_words ok
    (by rw [len]; decide)
  obtain ⟨_,n,Q,v,_,_,_,h,_,exec,rel,halt⟩ := seed_fetched_correct run safe self_initial_rel
  have eq (C : List Instr) (hz : usesZeroTemp C = false) : Reloc.program C = lowerA C := by
    rw [Reloc.program_eq,lowerProgram,hz]; rfl
  rw [eq seedCode seed_ordinary,ok] at h; cases h
  have bound : u.mem (NativeElf.base-1) ≤ NativeElf.payload + NativeElf.maxWords := by
    rw [pub.1,len]; decide
  refine ⟨P,n,v,ok,len,exec,halt,((output_eq rel (Nat.le_refl _) bound).2.trans pub.2),?_⟩
  intro prior stage r
  rw [finish_target rel (Nat.le_refl _) bound,commit prior stage r]

end FormLang.Stage2.NativeBootstrap
