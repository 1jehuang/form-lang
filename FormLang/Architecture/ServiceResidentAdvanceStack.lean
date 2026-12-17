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
open Sys.KReady.X64 (addr)

private theorem saveRule {n r : Nat} (hn : n < 6) (hr : r ≠ RSP) : Rule n (.push r) := by
  intro x reg mark
  unfold Mark at mark
  rw [ite_eq_left (by omega)] at mark
  obtain ⟨sp, r6⟩ := mark
  have slot : Saves (x.r RSP - 8) := by unfold Saves; omega
  have hit := reg.stack _ slot true
  obtain ⟨step, regs, mem, st⟩ := Dispatch.Low.pushSlot (t := x) hr hit
  have outside : ∀ a, ¬ Saves a → (exec1 (.push r) x).m.mem a = x.m.mem a := by
    intro a ha
    have ne : a ≠ x.r RSP - 8 := fun e => ha (e.symm ▸ slot)
    rw [mem]
    simp [X86.upd, ne]
  have closed : Closed x (exec1 (.push r) x) := fun a ha _ => outside a ha
  refine ⟨⟨slot, hit⟩, reg.move st closed ?_, closed, ?_⟩
  · rw [outside (addr CUR) (by unfold Saves addr CUR Sys.KReady.X64.base; omega)]
    exact reg.cur
  · intro q hq
    change some ((n : Int) + 1) = some q at hq
    cases hq
    rw [show ((n : Int) + 1).toNat = n+1 by omega]
    unfold Mark
    rw [ite_eq_left (show n+1 ≤ 6 from hn)]
    exact ⟨by rw [step, sp]; omega, (regs 6 (by decide)).trans r6⟩

theorem saves : Block 0 [.push 3, .push 5, .push 12, .push 13, .push 14, .push 15] :=
  .cons (saveRule (by decide) (by decide)) <|
  .cons (saveRule (by decide) (by decide)) <|
  .cons (saveRule (by decide) (by decide)) <|
  .cons (saveRule (by decide) (by decide)) <|
  .cons (saveRule (by decide) (by decide)) <|
  .cons (saveRule (by decide) (by decide)) .nil

#print axioms saves

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
