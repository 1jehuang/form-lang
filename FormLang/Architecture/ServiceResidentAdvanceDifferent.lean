import FormLang.Architecture.ServiceResidentAdvanceDistance

/-! Probe distances in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem different {x y : XSt} {i m : Nat} {c : Call} (hi : i < 16) (small : m < 2^16)
    (a : Invocation 16 64 (Sys.Kernel.rec i) (maskFlag (Scheduler.unmark m i)) c)
    (yes : c.output.regs 20 = 1) (p : Scheduler.Pick x y (Scheduler.unmark m i) c) :
    c.owner ≠ i ∧ 1 ≤ c.probes ∧ c.probes ≤ 15 ∧ c.owner = (i+c.probes)%16 ∧
      c.output.mem CUR = Sys.Kernel.rec c.owner := by
  have ne : c.owner ≠ i := by
    intro eq
    have bit := (Echo.picked p).2
    rw [p.mask, eq] at bit
    have off := congrFun (Scheduler.unmark_flags small i) i
    simp [Scheduler.flag_eq, bit, Isa.upd] at off
  obtain ⟨lo, upper, pos⟩ := scan ⟨i, hi, rfl⟩ a yes
  have loc := pos i hi rfl
  refine ⟨ne, lo, ?_, loc, ?_⟩
  · apply Nat.le_of_not_gt
    intro h
    have full : c.probes = 16 := by omega
    rw [full, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at loc
    exact ne loc
  · rcases a.result hi with ⟨_, _, _, _, pick⟩ | ⟨_, _, idle⟩
    · rw [pick.owner]; exact pick.cur
    · exact absurd (idle.1.symm.trans yes) (by decide)

#print axioms different
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
