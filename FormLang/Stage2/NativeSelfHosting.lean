import FormLang.Stage2.NativeBackendSafe
import FormLang.Stage2.NativeLiteralSafe

/-! Full safety and self-hosting in the GP-relative RV64 machine model.
No evaluation certificate, dynamic arithmetic hypothesis or trace is needed.
The structural compiler proof excludes MMIO. NativeDelivery uses that
stronger invariant to transport the result to physical data RAM. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost Backend.Rv64 NativeBootStub

/-- All dynamic loads, stores and additions of the self-compiler, including
its own machine-code encoder, satisfy the backend safety predicate. -/
theorem self_safe : ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText) := by
  intro q u c i path read
  exact self_safe_of_literal NativeLiteral.emit_safe path read

/-- The finite arithmetic check succeeds for some fuel. This does not assert
an exact step count or use a runtime evaluator as an axiom. -/
theorem safety_certificate : ∃ fuel, checkSafeRun seedCode Resource.memoryEnd fuel 0
    (initialForm selfText) = true :=
  (self_safe_iff (initial_text selfText)).mp self_safe

/-- The cold reference image can be loaded, booted, and executed again from
its own output. Both initial counter values are arbitrary. -/
theorem self_hosted (first second : Nat) : TwoGenerations first second :=
  twice_of_safe self_safe first second

/-- Every admissible source whose ordinary lowering succeeds and fits is safe,
not just compiler self-input. The output is the corresponding complete ELF. -/
theorem compile_recorded {data file : Artifact.Bytes} (span : Artifact.input data = some file)
    {p xs} (hp : Front.parse (Artifact.codes data) = some p)
    (fit : Validated.WordsFit (Artifact.codes data)) (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) :
    ∃ img P n v, image seedCode = .ok img ∧ decodePayload (elf img).data.toList = some P ∧
      RSteps P 0 (initialTarget (Artifact.codes data)) 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      Recorded (compile p) (targetMemory GP_VA v) ∧
      output (targetMemory GP_VA v) = (compilerImage xs).data.toList ∧
      Commit (targetMemory GP_VA v) data.length (compilerImage xs).data.toList := by
  let cs := Artifact.codes data
  have small : ∀ c ∈ cs, c < 2^32 := by
    intro c hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    exact Nat.lt_trans x.toNat_lt (by decide : 256 < 2^32)
  have input : Loaded cs (initialForm cs) := (load_text span ⟨fun _ => 0,fun _ => 0⟩).2
  have init := initial_rel cs (fun c hc => Nat.lt_trans (small c hc) (by decide))
  obtain ⟨u,c,run,pub,form,commit⟩ := commit_recorded input hp fit ok size
  obtain ⟨_,n,Q,v,_,_,_,hq,_,exec,rel,halt⟩ := seed_fetched_correct run
    (admitted_safe NativeLiteral.emit_safe input small hp fit ok size) init
  obtain ⟨P,lower,len,words⟩ := seed_lowered
  have eq (C : List Instr) (hz : usesZeroTemp C = false) : Reloc.program C = lowerA C := by
    rw [Reloc.program_eq,lowerProgram,hz]; rfl
  rw [eq seedCode seed_ordinary,lower] at hq; cases hq
  have bound : u.mem (NativeElf.base-1) ≤ NativeElf.payload + NativeElf.maxWords := by
    rw [pub.1]; unfold NativeElf.maxWords; omega
  have img := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  refine ⟨_,_,n,v,img,decode_image lower (by rw [len]; decide),decoded_steps exec,
    fetch_map_ecall halt,form.transfer ?_,(output_eq rel (Nat.le_refl _) bound).2.trans pub.2,?_⟩
  · intro i _ hi
    have top := Nat.lt_of_le_of_lt hi form.table_lt_elf
    exact rel.mem i (Nat.lt_trans top (by decide : NativeElf.base - 1 < Resource.memoryEnd))
  have length : data.length = cs.length := by simp [cs,Artifact.codes]
  intro prior stage r
  rw [NativePublication.finish_target rel (Nat.le_refl _) bound,length,commit prior stage r]

theorem compile_file {data file : Artifact.Bytes} (span : Artifact.input data = some file)
    {p xs} (hp : Front.parse (Artifact.codes data) = some p)
    (fit : Validated.WordsFit (Artifact.codes data)) (ok : lowerA (compile p) = .ok xs)
    (size : xs.length * 4 ≤ 0xec000) :
    ∃ img P n v, image seedCode = .ok img ∧ decodePayload (elf img).data.toList = some P ∧
      RSteps P 0 (initialTarget (Artifact.codes data)) 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      output (targetMemory GP_VA v) = (compilerImage xs).data.toList ∧
      Commit (targetMemory GP_VA v) data.length (compilerImage xs).data.toList := by
  obtain ⟨img,P,n,v,seed,dec,run,stop,_,out,commit⟩ := compile_recorded span hp fit ok size
  exact ⟨img,P,n,v,seed,dec,run,stop,out,commit⟩

end FormLang.Stage2.NativeBootstrap
