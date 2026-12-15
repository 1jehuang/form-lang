import FormLang.Architecture.ServiceResidentPagesWalk
import FormLang.Architecture.ServicePilotLoadedRun
import FormLang.Architecture.ServicePilotFrameMachine

/-! Use the existing ELF32 `PT_LOAD` interpreter, not the pilot artifact or
its fixed segment extents. Only the resident envelope and the two linked
job/table checks are needed. Initial RAM and non-memory state are arbitrary. -/
namespace FormLang.Architecture.ServiceResidentPages
open Sys.KBootPages BootByteWalk
open Backend.X64 (XSt)
open ServicePilotLoadedRun (Segment decode segments load installed loadedSt)

variable {b : ByteArray}

private theorem decodeLoad {i off pa filesz memsz flags : Nat}
    (h : segment b i off pa filesz memsz flags) :
    decode b 52 i = some ⟨off,pa,filesz,memsz⟩ := by
  simp only [segment,decide_eq_true_eq] at h
  obtain ⟨ty,src,_,dst,sz,mem,_⟩ := h
  change (if field b i 0 = 1 then
    some (⟨field b i 4, field b i 12, field b i 16, field b i 20⟩ : Segment) else none) = _
  rw [ite_eq_left ty,src,dst,sz,mem]

/-- All four loads are obtained by decoding the file itself. In particular
no later load can replace a single table, arena, or job record byte. -/
theorem decoded (h : check b) :
    segments b = [⟨0x1000,0x100000,field b 0 16,field b 0 16⟩,
      ⟨0x2000,0x101000,0x16000,field b 1 20⟩,
      ⟨0x18000,field b 2 12,field b 2 16,field b 2 16⟩,
      ⟨field b 3 4,0x200000,field b 3 16,field b 3 16⟩] ∧
    0x16000 ≤ field b 1 20 ∧ 0x101000 + field b 1 20 ≤ field b 2 12 ∧
    field b 2 12 + field b 2 16 ≤ 0x200000 := by
  have env := (checked h).1
  simp only [envelope, Bool.and_eq_true, decide_eq_true_eq] at env
  obtain ⟨⟨⟨⟨⟨header,boot⟩,data⟩,controller⟩,guest⟩,_,_,sep,limit,_⟩ := env
  obtain ⟨_,_,_,_,table,_,_,count,stack,_⟩ := header
  refine ⟨?_,?_,sep,limit⟩
  · have skip : decode b 52 4 = none := by
      change le b (52 + 32*4) 4 = 0x6474e551 at stack
      rw [decode,ite_eq_right (show le b (52 + 32*4) 4 ≠ 1 by rw [stack]; decide)]
    rw [segments,table,count,show List.range 5 = [0,1,2,3,4] by rfl]
    simp only [List.filterMap_cons, decodeLoad boot, decodeLoad data,
      decodeLoad controller, decodeLoad guest, skip, List.filterMap_nil]
  · simp only [segment,decide_eq_true_eq] at data
    obtain ⟨_,_,_,_,_,_,_,_,_,size,_⟩ := data
    exact size

theorem data_byte (h : check b) (ram : Bytes) (a : Nat) (lo : 0x101000 ≤ a)
    (hi : a < 0x117000) : load b ram a = b[0x2000 + (a - 0x101000)]?.getD 0 := by
  obtain ⟨layout,size,sep,_⟩ := decoded h
  simp only [load,layout,List.foldl_cons,List.foldl_nil,installed]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]

theorem cold_word (h : check b) (ram : Bytes) (a : Nat) (lo : 0x101000 ≤ a)
    (hi : a + 8 ≤ 0x117000) : word (load b ram) a = BootCacheWalk.byteImageMem b a := by
  suffices ∀ n a, 0x101000 ≤ a → a+n ≤ 0x117000 →
      readLE (load b ram) a n = le b (0x2000 + (a - 0x101000)) n from this 8 a lo hi
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p hp bound
    rw [readLE,le,data_byte h ram _ hp (by omega),ih _ (by omega) (by omega),
      show 0x2000+(p+1-0x101000) = 0x2000+(p-0x101000)+1 by omega]

theorem realizes (h : check b) (ram : Bytes) : BootCacheWalk.ByteRealizes b (word (load b ram)) := by
  intro t l hl i hi
  rw [cold_word h]
  · exact BootCacheWalk.byteImageMem_realizes b t l hl i hi
  all_goals cases t <;> simp only [root] <;> omega

/-- Nonvacuous input to the live frame builder: this loader supplies both
sets of physical table words and the exact root word of A's linked job. -/
theorem source (h : check b) (x : XSt) (ram : Bytes) :
    ServicePilotFrameMachine.Source b (loadedSt b x ram) :=
  ⟨ServicePilotTableBridge.byteTables_of_realizes (realizes h ram),
    (cold_word h ram (BootPair.token false + 8) (by decide) (by decide)).trans
      (ServicePilotIretLink.record_root b)⟩

end FormLang.Architecture.ServiceResidentPages
