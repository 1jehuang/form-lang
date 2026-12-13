import FormLang.Stage2.NativeResult
import FormLang.Stage2.NativeSourceProof
import FormLang.Stage2.NativeBody
import FormLang.Stage2.NativeWordBounds

/-! Self-compilation through the real production frontend and native passes.
No correct-output premise, execution trace or reference compiler run is an input.
The Form statement is unconditional on the loaded self text. For RV64 execution
we state the backend's address, arithmetic and machine-state assumptions. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost Front Backend.Rv64

def selfText := source.toList.map Char.toNat

def compilerImage (P : List RInstr) := elf (NativeElf.bootImage (P.map RInstr.encode))

/-- Every admitted source with an ordinary, fitting lowering reaches the ELF
publication point. No serialized tree, prepared table, or empty RAM is assumed. -/
theorem emits_elf {cs s p xs} (input : Loaded cs s) (hp : parse cs = some p)
    (fit : Validated.WordsFit cs) (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) :
    ∃ u c, FetchRun s seedCode.length u c ∧ Published xs u :=
  compile_to input hp fit (body_run ok size)

/-- Compile against the ordinary production image builder, not just the
payload encoder. Virtual zero temporaries have no physical Form register. -/
theorem reference_elf {cs s p xs} (input : Loaded cs s) (hp : parse cs = some p)
    (fit : Validated.WordsFit cs) (ok : lowerA (compile p) = .ok xs)
    (normal : usesZeroTemp (compile p) = false) (size : xs.length * 4 ≤ 0xec000) :
    ∃ img u c, image (compile p) = .ok img ∧ FetchRun s seedCode.length u c ∧
      u.mem (NativeElf.base-1) = NativeElf.payload + xs.length ∧
      output u.mem = (elf img).data.toList ∧ (∀ i ∈ xs, i.encode < 2^32) := by
  obtain ⟨u,c,run,stop,bytes⟩ := emits_elf input hp fit ok size
  have words : Reloc.words (compile p) = .ok (xs.map RInstr.encode) := by
    rw [Reloc.words_eq,lower,lowerProgram,ite_eq_right (by simp [normal]),ok]; rfl
  have img := NativeElf.image_eq _ _ words (by rw [List.length_map]; unfold NativeElf.maxWords; omega)
  exact ⟨_,u,c,img,run,stop,bytes,NativeWordBounds.lowerA_bound ok⟩

/-- On its own source, the fetched compiler writes the complete bootable image
of its own production lowering. The length includes the 0x5000-byte envelope. -/
theorem self_compile {s : MSt} (input : At s.mem TXT (selfText ++ [0])) :
    ∃ P u c, lowerA seedCode = .ok P ∧ P.length = 5555 ∧
      Reloc.words seedCode = .ok (P.map RInstr.encode) ∧
      FetchRun s seedCode.length u c ∧ u.mem (NativeElf.base-1) = NativeElf.base + 10675 ∧
      output u.mem = (compilerImage P).data.toList := by
  obtain ⟨P,ok,len,words⟩ := seed_lowered
  have loaded : Loaded selfText s := ⟨source_nul_free,source_length,input⟩
  obtain ⟨u,c,run,stop,bytes⟩ := emits_elf (p := program) loaded source_parse source_words ok
    (by rw [len]; decide)
  rw [len] at stop
  exact ⟨P,u,c,ok,len,words,run,stop,bytes⟩

/-- Fixed point against the independent stage-zero `image` function for every
initial register file and RAM containing the printed compiler. -/
theorem self_reference {s : MSt} (input : At s.mem TXT (selfText ++ [0])) :
    ∃ img u c, image seedCode = .ok img ∧ FetchRun s seedCode.length u c ∧
      u.mem (NativeElf.base-1) = NativeElf.base + 10675 ∧ output u.mem = (elf img).data.toList := by
  obtain ⟨P,u,c,_,len,words,run,stop,bytes⟩ := self_compile input
  have eq := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  exact ⟨_,u,c,eq,run,stop,bytes⟩

/-- One self-hosted RV64 generation. The *executing* instruction list is
exactly the one encoded in the output. `Rel` uses GP-relative byte memory. -/
theorem reproduce {s gp N t} (input : At s.mem TXT (selfText ++ [0]))
    (safe : ReachableSafe seedCode N 0 s) (init : Rel gp N s t) (room : Resource.memoryEnd ≤ N) :
    ∃ P n v, lowerA seedCode = .ok P ∧ P.length = 5555 ∧
      Reloc.words seedCode = .ok (P.map RInstr.encode) ∧
      RSteps P 0 t 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      targetMemory gp v (NativeElf.base-1) = NativeElf.base + 10675 ∧
      output (targetMemory gp v) = (compilerImage P).data.toList := by
  obtain ⟨P,u,c,ok,len,words,run,stop,bytes⟩ := self_compile input
  obtain ⟨Q,n,v,h,exec,halt,ptr,out⟩ := native_result run safe init room (by rw [stop]; decide)
  rw [ok] at h
  cases h
  exact ⟨P,n,v,ok,len,words,exec,halt,ptr.trans stop,out.trans bytes⟩

/-- Two fresh executions on the same source, allowing unrelated initial RAM.
The production loader is outside the model. Both executions use exactly the
program whose ELF bytes the first execution emits. -/
theorem two_native_generations {s₁ s₂ : MSt} {gp N t₁ t₂}
    (in₁ : At s₁.mem TXT (selfText ++ [0])) (in₂ : At s₂.mem TXT (selfText ++ [0]))
    (safe₁ : ReachableSafe seedCode N 0 s₁) (safe₂ : ReachableSafe seedCode N 0 s₂)
    (init₁ : Rel gp N s₁ t₁) (init₂ : Rel gp N s₂ t₂) (room : Resource.memoryEnd ≤ N) :
    ∃ P n m v w, lowerA seedCode = .ok P ∧ fetchR P 5554 = some .ecall ∧
      RSteps P 0 t₁ 5554 v n ∧ output (targetMemory gp v) = (compilerImage P).data.toList ∧
      RSteps P 0 t₂ 5554 w m ∧ output (targetMemory gp w) = output (targetMemory gp v) := by
  obtain ⟨P,n,v,h,_,_,first,halt,_,image₁⟩ := reproduce in₁ safe₁ init₁ room
  obtain ⟨Q,m,w,k,_,_,second,_,_,image₂⟩ := reproduce in₂ safe₂ init₂ room
  rw [h] at k; cases k
  exact ⟨P,n,m,v,w,h,halt,first,image₁,second,image₂.trans image₁.symm⟩

end FormLang.Stage2.NativeBootstrap
