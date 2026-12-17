import FormLang.Architecture.ServiceResidentAdvanceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem repeatScan : Block 29 [.movR 14 12, .zero 13, .subR 14 3, .cmovb 14 13,
    .movR 12 14, .jmp (-20)] := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
  all_goals
    refine plain ?_ ?_ ?_ ?_
    · intro x; trivial
    · intro x
      first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
            | by_cases h : x.cf = true <;> simp only [exec1, h, ↓reduceIte, Bool.false_eq_true] <;>
                exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · intro x
      first | rfl | by_cases h : x.cf = true <;> simp [exec1, h, XSt.set]
    · intro x m q step
      cases step
      change scanning x at m
      change scanning _
      first | exact m | by_cases h : x.cf = true <;> simp only [exec1, h, ↓reduceIte, Bool.false_eq_true] <;> exact m

#print axioms repeatScan

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
