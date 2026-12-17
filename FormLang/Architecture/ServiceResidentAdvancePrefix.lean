import FormLang.Architecture.ServiceResidentAdvanceScan
import FormLang.Architecture.ServiceResidentAdvanceLift
import FormLang.Architecture.ServiceResidentAdvanceLeft

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z}

/-- Split only on the *proved* wire cost. The crossing instruction is
accounted to the ACK, and the selector starts on the next instruction. -/
theorem Cycle.reached (h : Cycle r u w k b) (ie : Bool) {i} (le : i ≤ k) :
    ∃ ph s, Cut r ie u w i (k-i) ph s := by
  cases h with
  | refused ex =>
    obtain ⟨_,_,cut⟩ := ex.reached r.armed ie i le
    exact ⟨_,_,lifted r cut⟩
  | @accepted price ack ret ex link passage =>
    by_cases early : i ≤ price
    · obtain ⟨ph,s,cut⟩ := ex.reached r.armed ie i early
      have tail := (ex.cut r.armed (cut.run_at (fun _ => none))).2.2.2
      rw [show price+ticks c gs-i = (price-i)+ticks c gs by omega]
      exact ⟨_,_,(lifted r cut).before_ack tail _⟩
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
      have defined := (passage.cut l).1.mpr (Nat.le_of_add_le_add_left le)
      cases part : run l (start ack) with
      | none => exact (defined part).elim
      | some s => exact ⟨_,_,scan_cut ex link passage part⟩

/-- Every defined prefix, including the first exit. Supplied tapes or
IRQs need not satisfy a fairness or delivery contract. -/
theorem Cycle.cut (h : Cycle r u w k b) {ie irq i ph}
    (path : drive origin ie u w irq i (beginAt v a.first (Echo.cursor a) a.out) = some ph) :
    i ≤ k ∧ (Final ph ↔ i = k) ∧ (∃ s, Cut r ie u w i (k-i) ph s) ∧
      drive origin ie u w irq (k-i) ph = some b := by
  obtain ⟨endAt,final⟩ := h.execute ie irq
  obtain ⟨bound,stop,rest⟩ := exact_time endAt final i
  have hi := bound.mp (by rw [path]; exact nofun)
  obtain ⟨_,s,p⟩ := h.reached ie hi
  cases Option.some.inj (path.symm.trans (p.reached irq))
  refine ⟨hi,⟨fun f => stop.mp ⟨_,path,f⟩,?_⟩,⟨_,p⟩,rest _ path⟩
  rintro rfl
  cases Option.some.inj (path.symm.trans endAt)
  exact final

#print axioms Cycle.reached
#print axioms Cycle.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
