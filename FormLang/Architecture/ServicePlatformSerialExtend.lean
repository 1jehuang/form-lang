import FormLang.Architecture.ServicePlatformConsole

namespace FormLang.Architecture.ServicePlatformSerialExtend
open BootSerialReturn Backend.X64StagedRun

/-- A completed queue consults only the prefix ending just before `j`. -/
theorem cursor {lsr good : Nat → Nat} {B n j : Nat} {bs : Backend.X64.Receipt.Bytes}
    (c : ServicePlatformQueue.cursor lsr B n bs = some j)
    (same : ∀ i, i < j → good i = lsr i) :
    ServicePlatformQueue.cursor good B n bs = some j := by
  induction bs generalizing n with
  | nil => exact c
  | cons b bs ih =>
    rw [ServicePlatformQueue.cursor,List.foldlM_cons] at c ⊢
    cases h : ServiceFinish.poll lsr n B <;> rw [h] at c
    · contradiction
    case some m =>
      have tail : ServicePlatformQueue.cursor lsr B m bs = some j := c
      have le := (ServicePlatformConsole.bounds tail).1
      obtain ⟨k,small,eq,hit,prior⟩ := ServiceFinish.poll_some_iff.mp h
      have step : ServiceFinish.poll good n B = some m := by
        refine ServiceFinish.poll_some_iff.mpr ⟨k,small,eq,?_,?_⟩
        · rw [same _ (by omega)]; exact hit
        · intro i lt
          rw [same _ (by omega)]; exact prior i lt
      rw [step]
      exact ih tail

/-- Each index in the consumed interval belongs to a successful poll. -/
private theorem covered {lsr B n j bs} (c : ServicePlatformQueue.cursor lsr B n bs = some j)
    (i : Nat) (lo : n ≤ i) (hi : i < j) : ∃ k < B, thre (lsr (i+k)) := by
  induction bs generalizing n with
  | nil => simp [ServicePlatformQueue.cursor] at c; omega
  | cons b bs ih =>
    rw [ServicePlatformQueue.cursor,List.foldlM_cons] at c
    cases h : ServiceFinish.poll lsr n B <;> rw [h] at c
    · contradiction
    case some m =>
      by_cases next : m ≤ i
      · exact ih (n := m) c next
      obtain ⟨k,small,eq,hit,_⟩ := ServiceFinish.poll_some_iff.mp h
      refine ⟨n+k-i,by omega,?_⟩
      rwa [show i+(n+k-i) = n+k by omega]

/-- Complete the observed prefix, without predicting any future device read. -/
theorem extend {lsr B j} (c : ServicePlatformQueue.cursor lsr B 0 wire = some j) :
    ∃ good, Within B good ∧ (∀ i, i < j → good i = lsr i) ∧
      ServicePlatformQueue.cursor good B 0 wire = some j := by
  let good := fun i => if i < j then lsr i else 0x20
  have same : ∀ i, i < j → good i = lsr i := fun _ lt => ite_eq_left lt
  have run := cursor c same
  refine ⟨good,?_,same,run⟩
  intro i
  by_cases lt : i < j
  · exact covered run i (Nat.zero_le _) lt
  have size : wire.length = 119 := Backend.X64.Receipt.wire_length _ _
  have limits := ServicePlatformConsole.bounds c
  rw [size] at limits
  refine ⟨0,by omega,?_⟩
  simp only [good,Nat.add_zero,ite_eq_right lt]
  unfold thre
  decide

theorem bound (lsr : Nat → Nat) (j : Nat) :
    ∃ good, Within (j+1) good ∧ ∀ i, i < j → good i = lsr i := by
  refine ⟨fun i => if i < j then lsr i else 0x20,?_,fun _ lt => ite_eq_left lt⟩
  intro n
  refine ⟨j,Nat.lt_succ_self _,?_⟩
  simp only [ite_eq_right (show ¬ n+j < j by omega)]
  unfold thre
  decide

end FormLang.Architecture.ServicePlatformSerialExtend
