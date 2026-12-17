import FormLang.Architecture.ServiceResidentAdvancePlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem advance_table {x y : XSt} {p m : Nat} {c : Call}
    (ptr : ∃ i, i < 16 ∧ p = Sys.Kernel.rec i) (small : x.r 13 < 2^16)
    (a : Invocation 16 64 p (maskFlag (x.r 13)) c) (yes : c.output.regs 20 = 1)
    (pick : Scheduler.Pick x y m c) :
    c.output.mem CUR = Sys.Kernel.rec c.owner ∧
    Scheduler.Table y (Sys.Kernel.rec c.owner) (Scheduler.unmark (y.r 13) c.owner) ∧
    Scheduler.unmark (y.r 13) c.owner < 2^16 := by
  obtain ⟨i, hi, rfl⟩ := ptr
  have cur : c.output.mem CUR = Sys.Kernel.rec c.owner := by
    rcases a.result hi with ⟨_, _, _, _, chosen⟩ | ⟨_, _, idle⟩
    · rw [chosen.owner]; exact chosen.cur
    · have := idle.1; omega
  refine ⟨cur, ?_, ?_⟩
  · rw [← cur, pick.mask]
    exact pick.after
  · rw [(Echo.picked pick).1]
    exact Scheduler.unmark_bound small _

#print axioms advance_table
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
