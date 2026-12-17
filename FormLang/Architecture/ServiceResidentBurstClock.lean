import FormLang.Architecture.ServiceResidentBurstRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)

theorem ticks_append (ps qs : List Action) : ticks (ps ++ qs) = ticks ps + ticks qs := by
  induction ps with
  | nil => simp [ticks]
  | cons a ps ih => cases a <;> simp [ticks, ih, Nat.add_right_comm]

theorem requests_append (ps qs : List Action) : requests (ps ++ qs) = requests ps ++ requests qs := by
  induction ps with
  | nil => rfl
  | cons a ps ih => cases a <;> simp [requests, ih]

theorem length (ps : List Action) : ticks ps + (requests ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons a ps ih => cases a <;> simp only [ticks, requests, List.length_cons] <;> omega

theorem split {ps : List Action} {k : Nat} (lt : k < ticks ps) :
    ∃ ls rs, ps = ls ++ .cpu :: rs ∧ ticks ls = k := by
  induction ps generalizing k with
  | nil => simp [ticks] at lt
  | cons a ps ih =>
    cases a with
    | cpu =>
      cases k with
      | zero => exact ⟨[], ps, rfl, rfl⟩
      | succ k =>
        obtain ⟨ls, rs, rfl, h⟩ := ih (Nat.lt_of_succ_lt_succ lt)
        exact ⟨.cpu :: ls, rs, rfl, congrArg Nat.succ h⟩
    | io r =>
      obtain ⟨ls, rs, rfl, h⟩ := ih lt
      exact ⟨.io r :: ls, rs, rfl, h⟩

#print axioms ticks_append
#print axioms requests_append
#print axioms length
#print axioms split

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
