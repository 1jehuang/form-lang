import FormLang.Architecture.ServiceResidentResponsiveInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe

/-- Every sample reports either an error or RX data, so no wake is needed. -/
theorem immediate {st : Status} (p : ∀ i, st i &&& 0x1e ≠ 0 ∨ st i &&& 1 ≠ 0)
    (irq : Mask.Supply) : Window st 0 ∧ ResponsiveInput st irq := by
  have w : Window st 0 := by
    intro i quiet
    have h := quiet 0 (Nat.zero_lt_succ _)
    exact (p i).elim (fun e => e h.1) (fun r => r h.2)
  exact ⟨w, supplied w (fun i q => False.elim (w i q))⟩

/-- Each sliding window contains the end of the aligned block it starts in.
This is a sufficient tape policy, not a hardware timing guarantee. -/
theorem periodic {st : Status} {irq : Mask.Supply} {cap : Nat}
    (endAt : ∀ k, ¬ Traffic.Quiet st false (k*(cap+1)+cap) 1)
    (wake : ∀ i, Traffic.Quiet st false i 1 → Mask.Offered irq i) :
    Window st cap ∧ ResponsiveInput st irq := by
  have w : Window st cap := by
    intro i quiet
    apply endAt (i / (cap+1))
    intro j hj
    have split := Nat.div_add_mod i (cap+1)
    rw [Nat.mul_comm (cap+1)] at split
    have bound := Nat.mod_lt i (show 0 < cap+1 by omega)
    rw [show i / (cap+1) * (cap+1) + cap + j = i + (cap - i % (cap+1)) by omega]
    exact quiet _ (by omega)
  exact ⟨w, supplied w wake⟩

#print axioms immediate
#print axioms periodic

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
