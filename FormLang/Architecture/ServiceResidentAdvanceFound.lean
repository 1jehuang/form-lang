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

private theorem storeCursor : Rule 25 (.st 14 10) := by
  intro x r m
  change scanning x ∧ x.r 14 = addr CUR at m
  have hit : Hit x.m (x.r 14) true := by
    rw [m.2]
    exact r.ring _ (by unfold Scheduler.GP; decide) true
  refine ⟨⟨m.2, hit⟩, ?_⟩
  have tr := Dispatch.Low.translate hit
  unfold XSt.r at tr
  simp only [exec1, x86, X86.step, tr]
  have closed : ∀ a, ¬ Saves a → a ≠ addr CUR →
      X86.upd x.m.mem (x.r 14) (x.r 10) a = x.m.mem a := by
    intro a _ ne
    simp [X86.upd, m.2, ne]
  refine ⟨r.move ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ closed ?_, closed, ?_⟩
  · change Row (X86.upd x.m.mem (x.r 14) (x.r 10) (addr CUR))
    rw [m.2]
    exact m.1.2.1
  · intro q h
    cases h
    exact m.1

theorem success : Block 24 [.leaS 14 15 5, .st 14 10, .movI 0 1, .movI 12 0, .jmp 6] := by
  refine .cons ?_ (.cons storeCursor (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
  all_goals refine @plain _ _ (fun _ => by trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl) ?_
  all_goals intro x m q h; cases h; change scanning x at m
  · refine ⟨?_, ?_⟩
    · exact ⟨⟨⟨m.1.1.1,m.1.1.2.1,m.1.1.2.2⟩,m.1.2⟩,m.2.1,m.2.2⟩
    · change x.r 15 + 8 * x.r 5 = addr CUR
      rw [m.1.1.2.2, m.1.2]; rfl
  · exact ⟨⟨⟨m.1.1.1,m.1.1.2.1,m.1.1.2.2⟩,m.1.2⟩,m.2.1,m.2.2⟩
  · exact ⟨⟨⟨m.1.1.1,m.1.1.2.1,m.1.1.2.2⟩,m.1.2⟩,m.2.1,m.2.2⟩
  · exact m

#print axioms success
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
