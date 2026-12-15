import FormLang.Architecture.ServicePlatformSerialCount

/-! A finite run of ready polls after an arbitrary initial delay. -/
namespace FormLang.Architecture.ServicePlatformSerialLate
open ServicePlatformQueue Backend.X64StagedRun

def stream (d n i : Nat) : Nat := if d ≤ i ∧ i < d+n then 0x20 else 0

theorem hits (d n j : Nat) : ServicePlatformSerialCount.hits (stream d n) j = min n (j-d) := by
  unfold ServicePlatformSerialCount.hits
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : d ≤ j ∧ j < d+n
    · simp [stream, h, show BootSerialReturn.thre 0x20 by decide]
      omega
    · simp [stream, h, show ¬ BootSerialReturn.thre 0 by decide]
      omega

private theorem size : wire.length = 119 := Backend.X64.Receipt.wire_length _ _

theorem last (d j : Nat) :
    (∃ B k, k ≤ j ∧ cursor (stream d 119) B 0 wire = some k) ↔ d+119 ≤ j := by
  rw [ServicePlatformSerialCount.completes, hits, size]
  omega

theorem short (d B : Nat) : cursor (stream d 118) B 0 wire = none := by
  cases c : cursor (stream d 118) B 0 wire with
  | none => rfl
  | some k =>
    have h := ServicePlatformSerialCount.count c
    rw [hits, hits, size] at h
    omega

end FormLang.Architecture.ServicePlatformSerialLate
