import FormLang.Architecture.ServiceResidentAdvanceRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)

private theorem restoreReg {n r : Nat} (lo : 35 ≤ n) (hi : n < 41) : Rule n (.pop r) := by
  intro x reg mark
  simp only [Mark, ite_eq_right (show ¬ n ≤ 6 by omega), ite_eq_left lo, popping] at mark
  have save : Saves (x.r RSP) := by unfold Saves; omega
  have hit := reg.stack _ save false
  have tr := Dispatch.Low.translate (m := x.m) (a := x.m.reg RSP) (w := false) hit
  refine ⟨⟨save, hit⟩, ?_⟩
  simp only [exec1, x86, X86.step, tr]
  refine ⟨reg.same ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl, fun _ _ _ => rfl, ?_⟩
  intro q h
  cases h
  simp only [Mark, ite_eq_right (show ¬ ((n : Int) + 1).toNat ≤ 6 by omega),
    ite_eq_left (show 35 ≤ ((n : Int) + 1).toNat by omega)]
  unfold popping
  simp
  omega

private theorem restoreRet : Rule 41 .ret :=
  plain (i := .ret) (fun _ => trivial) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ => rfl)
    (by intro x _ q h; cases h)

theorem restores : Block 35 [.pop 15, .pop 14, .pop 13, .pop 12, .pop 5, .pop 3, .ret] := by
  iterate 6 refine .cons (restoreReg (by decide) (by decide)) ?_
  exact .cons restoreRet .nil

#print axioms restores
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
