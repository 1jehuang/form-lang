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
open Dispatch.Low (Stable Hit)
open Sys.KReady.X64 (addr)
open Isa

private theorem cursorLoad : Rule 9 (.ld 10 14) := by
  intro x r m
  change indexed x ∧ x.r 14 = addr CUR at m
  have gp : Scheduler.GP (x.r 14) := by rw [m.2]; exact ⟨by decide, by decide⟩
  have hit := r.ring _ gp false
  refine ⟨⟨gp, hit⟩, ?_⟩
  have load : exec1 (.ld 10 14) x = (Dispatch.Low.touch x (x.r 14)).set 10 (x.m.mem (x.r 14)) := by
    have tr := Dispatch.Low.translate hit
    change X86.xlate x.m (x.m.reg 14) false = _ at tr
    simp only [exec1, x86, X86.step, tr]
    rfl
  rw [load, m.2]
  refine ⟨r.same ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl, fun _ _ _ => rfl, ?_⟩
  intro q h
  cases h
  exact ⟨m.1, r.cur⟩

theorem prologue : Block 6 [.movI 15 0x600000, .movI 5 60, .leaS 14 15 5, .ld 10 14,
    .movI 11 3, .movI 3 1, .movI 0 0, .lea 12 7 0] := by
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons cursorLoad (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))))
  all_goals
    apply plain
    · exact fun _ => trivial
    · exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact fun _ => rfl
    intro x m q h
    cases h
  · change saving 6 x at m
    exact ⟨m.1, m.2, rfl⟩
  · exact ⟨m, rfl⟩
  · change indexed x at m
    refine ⟨m, ?_⟩
    change x.r 15 + 8 * x.r 5 = addr CUR
    rw [m.1.2.2, m.2]
    rfl
  · change indexed x ∧ Row (x.r 10) at m
    exact ⟨m.1, m.2, rfl⟩
  all_goals exact m

#print axioms prologue

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
