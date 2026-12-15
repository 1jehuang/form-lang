import FormLang.Architecture.ServicePlatformPaidSerial

/-! Finite poll limits and the first completing prefix of the paid serial plan. -/
namespace FormLang.Architecture.ServicePlatformBootPlan
open Backend.X64StagedRun (wire)
open ServicePlatformSerialCount (hits)

private theorem size : wire.length = 119 := Backend.X64.Receipt.wire_length _ _

theorem enough (lsr : Nat → Nat) (limit : Nat) :
    (ServicePlatformPaidSerial.plan lsr limit).isSome ↔ 119 ≤ hits lsr limit := by
  rw [← size, ← ServicePlatformSerialCount.completes, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨j,n,l,i⟩, eq⟩
    obtain ⟨⟨_,_,costs,_,_⟩, le⟩ := ServicePlatformPaidSerial.plan_eq.mp eq
    obtain ⟨B,c⟩ := ServicePlatformSerialBudget.cursor_eq costs
    exact ⟨B,j,le,c⟩
  · rintro ⟨B,j,le,c⟩
    obtain ⟨a,b,i,costs⟩ := ServicePlatformSerialCosts.available c
    exact ⟨(j,12627+a,12627+b,i), ServicePlatformPaidSerial.plan_eq.mpr
      ⟨⟨a,b,costs,rfl,rfl⟩,le⟩⟩

theorem first {lsr j n l i} (b : ServicePlatformPaidSafety.Budget lsr j n l i) :
    hits lsr j = 119 ∧ (∀ k, k < j → hits lsr k < 119) ∧ 119 ≤ j := by
  obtain ⟨_,_,costs,_,_⟩ := b
  obtain ⟨B,c⟩ := ServicePlatformSerialBudget.cursor_eq costs
  have eq : hits lsr j = 119 := by
    rw [ServicePlatformSerialCount.count c, size, show hits lsr 0 = 0 from rfl]
  refine ⟨eq, by rw [← size]; exact ServicePlatformSerialCount.first c, ?_⟩
  rw [← eq]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)

end FormLang.Architecture.ServicePlatformBootPlan
