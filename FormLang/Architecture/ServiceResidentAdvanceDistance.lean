import FormLang.Architecture.ServiceResidentRefusal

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

theorem scan {p m : Nat} {c : Call} (ptr : ∃ i, i < 16 ∧ p = Sys.Kernel.rec i)
    (a : Invocation 16 64 p (maskFlag m) c) (yes : c.output.regs 20 = 1) :
    1 ≤ c.probes ∧ c.probes ≤ 16 ∧ ∀ i, i < 16 → p = Sys.Kernel.rec i →
      c.owner = (i+c.probes)%16 := by
  obtain ⟨i, hi, rfl⟩ := ptr
  rcases a.result hi with ⟨k, hk, _, cost, pick⟩ | ⟨_, _, idle⟩
  · rw [Call.hit_probes cost, pick.owner]
    refine ⟨by omega, by omega, ?_⟩
    intro j _ eq
    unfold Sys.Kernel.rec at eq
    have : j = i := by omega
    subst j
    rfl
  · exact absurd (idle.1.symm.trans yes) (by decide)

theorem drained {p m : Nat} {c : Call} (ptr : ∃ i, i < 16 ∧ p = Sys.Kernel.rec i)
    (a : Invocation 16 64 p (maskFlag m) c) (no : c.output.regs 20 = 0) :
    c.probes = 16 ∧ c.output.mem CUR = p := by
  obtain ⟨i, hi, rfl⟩ := ptr
  rcases a.result hi with ⟨_, _, _, _, pick⟩ | ⟨_, cost, idle⟩
  · exact absurd (no.symm.trans pick.1) (by decide)
  · exact ⟨Call.miss_probes cost, by rw [idle.2.2, a.cur]⟩

#print axioms scan
#print axioms drained
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
