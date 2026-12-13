import FormLang.Stage2.NativeAgreement
import FormLang.Stage2.Artifact

/-! Read the compiler result from the RV64 execution model. The ISA proof
uses word addresses. The target uses byte addresses relative to GP. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost Front Backend.Rv64

private theorem ordinary {C : List Instr} {ws : List Nat}
    (ok : Reloc.words C = .ok ws) (nz : usesZeroTemp C = false) :
    ∃ xs, lowerA C = .ok xs ∧ ws = xs.map RInstr.encode := by
  rw [Reloc.words_eq] at ok
  unfold lower lowerProgram at ok
  rw [nz] at ok
  cases h : lowerA C with
  | error e => rw [h] at ok; cases ok
  | ok xs => rw [h] at ok; cases ok; exact ⟨xs,rfl,rfl⟩

private theorem normal_program (C : List Instr) (nz : usesZeroTemp C = false) :
    Reloc.program C = lowerA C := by rw [Reloc.program_eq,lowerProgram,nz]; rfl

theorem seed_lowered : ∃ xs, lowerA seedCode = .ok xs ∧ xs.length = 5555 ∧
    Reloc.words seedCode = .ok (xs.map RInstr.encode) := by
  obtain ⟨ws,hw,len⟩ := seed_words
  obtain ⟨xs,h,rfl⟩ := ordinary hw seed_ordinary
  exact ⟨xs,h,by simpa using len,hw⟩

/-- The self-build reads the published cursor, not an expected image size. -/
def output (m : Nat → Nat) : List UInt8 :=
  words32 ((List.range (m (NativeElf.base-1) - NativeElf.base)).map
    fun i => m (NativeElf.base+i))

def targetMemory (gp : Nat) (t : RSt) (a : Nat) := t.mem (gp + 8*a)

theorem output_eq {gp N s t} (h : Rel gp N s t) (room : Resource.memoryEnd ≤ N)
    (endp : s.mem (NativeElf.base-1) ≤ NativeElf.payload + NativeElf.maxWords) :
    targetMemory gp t (NativeElf.base-1) = s.mem (NativeElf.base-1) ∧
      output (targetMemory gp t) = output s.mem := by
  have cap : NativeElf.payload + NativeElf.maxWords < Resource.memoryEnd := by decide
  have eq : targetMemory gp t (NativeElf.base-1) = s.mem (NativeElf.base-1) :=
    h.mem _ (Nat.lt_of_lt_of_le (by decide : NativeElf.base-1 < Resource.memoryEnd) room)
  refine ⟨eq,?_⟩
  unfold output; rw [eq]
  apply congrArg words32; apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact h.mem _ (by omega)

/-- Every *completed* compiler run corresponds to the checked seed's ordinary
RV64 lowering under the backend's explicit memory and arithmetic premises. -/
theorem native_result {s u c gp N t} (run : FetchRun s seedCode.length u c)
    (safe : ReachableSafe seedCode N 0 s) (init : Rel gp N s t) (room : Resource.memoryEnd ≤ N)
    (bound : u.mem (NativeElf.base-1) ≤ NativeElf.payload + NativeElf.maxWords) :
    ∃ P n v, lowerA seedCode = .ok P ∧ RSteps P 0 t 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      targetMemory gp v (NativeElf.base-1) = u.mem (NativeElf.base-1) ∧
      output (targetMemory gp v) = output u.mem := by
  obtain ⟨_,n,P,v,_,_,_,ok,_,exec,rel,halt⟩ := seed_fetched_correct run safe init
  rw [normal_program seedCode seed_ordinary] at ok
  exact ⟨P,n,v,ok,exec,halt,output_eq rel room bound⟩

/-- Complete byte ingress for this production guest. No token adapter is used. -/
theorem load_text {data file : Artifact.Bytes} (span : Artifact.input data = some file) (s : MSt) :
    Artifact.cells file = some (Artifact.codes data ++ [0]) ∧
    Loaded (Artifact.codes data) {s with mem := loadImg s.mem TXT (Artifact.codes data ++ [0])} := by
  unfold Artifact.input at span
  split at span
  · rename_i h
    cases span
    refine ⟨Artifact.cells_framed data,?_,by simpa [Artifact.codes] using h.2.1,?_⟩
    · intro c hc hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
      have hx0 : x = 0 := UInt8.toNat_inj.mp hz
      exact h.2.2 (hx0 ▸ hx)
    · intro i hi; simp at hi; simp [loadImg,hi]
  · contradiction

/-- Malformed sources, noncanonical records and oversized numerals run to the
monitor with both failure sentinels, even if the entry memory held stale data. -/
theorem native_reject {cs s gp N t} (input : Loaded cs s) (bad : ¬Admitted cs)
    (safe : ReachableSafe seedCode N 0 s) (init : Rel gp N s t) (room : Resource.memoryEnd ≤ N) :
    ∃ P n v, lowerA seedCode = .ok P ∧ RSteps P 0 t 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      targetMemory gp v LENW = 0 ∧ targetMemory gp v (NativeElf.base-1) = 0 := by
  obtain ⟨u,c,run,fail,clear⟩ := reject_all input bad
  obtain ⟨_,n,P,v,_,_,_,ok,_,exec,rel,halt⟩ := seed_fetched_correct run safe init
  rw [normal_program seedCode seed_ordinary] at ok
  exact ⟨P,n,v,ok,exec,halt,
    (rel.mem _ (Nat.lt_of_lt_of_le (by decide : LENW < Resource.memoryEnd) room)).trans fail,
    (rel.mem _ (Nat.lt_of_lt_of_le (by decide : NativeElf.base-1 < Resource.memoryEnd) room)).trans clear⟩

end FormLang.Stage2.NativeBootstrap
