import FormLang.Stage2.NativeFixedPoint

/-! Concrete payload-entry states for the self build. The boot monitor and
loader establish an entry convention, not a separate assumed simulation relation.
Memory here is the virtual, word-valued memory of `RSt`, not physical RAM. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost Front Backend.Rv64

def initialForm (text : List Nat) : MSt :=
  ⟨fun _ => 0, loadImg (fun _ => 0) TXT (text ++ [0])⟩

/-- The boot monitor clears x5 through x31 and sets GP. Reads of aligned
addresses in the GP window select the corresponding zero-extended cell. -/
def initialTarget (text : List Nat) : RSt :=
  ⟨fun r => if r = GP then GP_VA else 0,
   fun addr => if GP_VA + 8*TXT ≤ addr ∧ addr < GP_VA + 8*(TXT + text.length) then
      text[(addr - (GP_VA + 8*TXT))/8]! else 0⟩

theorem initial_text (text : List Nat) : At (initialForm text).mem TXT (text ++ [0]) := by
  intro i h
  simp at h
  simp [initialForm,loadImg,h]

private theorem cell (text : List Nat) (a : Nat) :
    (initialForm text).mem a = if TXT ≤ a ∧ a < TXT + text.length then text[a-TXT]! else 0 := by
  simp only [initialForm,loadImg,List.length_append,List.length_singleton]
  split
  · split
    · have hi : a-TXT < text.length := by omega
      have he : (text ++ [0])[a-TXT]! = text[a-TXT]! := by
        simp [hi,show a-TXT < text.length + 1 by omega,List.getElem_append_left]
      exact he
    · have last : a-TXT = text.length := by omega
      rw [last,getElem!_pos _ _ (by simp),List.getElem_append_right (by omega)]
      simp
  · rw [ite_eq_right (by omega)]

theorem initial_rel (text : List Nat) (small : ∀ v ∈ text, v < 2^64) :
    Rel GP_VA Resource.memoryEnd (initialForm text) (initialTarget text) := by
  refine ⟨rfl,?_,?_,?_,?_,by decide⟩
  · intro r _; simp [initialTarget,initialForm,GP,show 5+r ≠ 3 by omega]
  · intro r _; exact Nat.zero_lt_succ _
  · intro a _
    rw [cell]
    simp only [initialTarget]
    split <;> split
    · rw [show (GP_VA+8*a-(GP_VA+8*TXT))/8 = a-TXT by omega]
    · omega
    · omega
    · rfl
  · intro a _
    rw [cell]; split
    · rw [getElem!_pos _ _ (by omega)]
      exact small _ (List.getElem_mem _)
    · decide

theorem self_initial_rel : Rel GP_VA Resource.memoryEnd (initialForm selfText)
    (initialTarget selfText) := by
  apply initial_rel
  intro v hv
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hv
  exact Nat.lt_trans c.val.toBitVec.isLt (by decide : 2^32 < 2^64)

/-- Cold self-compilation has no symbolic entry-state or window-size premise.
The remaining safety condition is about executed instructions, not output. -/
theorem cold_reproduce (safe : ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText)) :
    ∃ P n v, lowerA seedCode = .ok P ∧ P.length = 5555 ∧
      Reloc.words seedCode = .ok (P.map RInstr.encode) ∧
      RSteps P 0 (initialTarget selfText) 5554 v n ∧ fetchR P 5554 = some .ecall ∧
      targetMemory GP_VA v (NativeElf.base-1) = NativeElf.base + 10675 ∧
      output (targetMemory GP_VA v) = (compilerImage P).data.toList :=
  reproduce (initial_text selfText) safe self_initial_rel (Nat.le_refl _)

end FormLang.Stage2.NativeBootstrap
