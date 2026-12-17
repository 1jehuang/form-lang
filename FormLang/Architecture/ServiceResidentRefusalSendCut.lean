import FormLang.Architecture.ServiceResidentRefusalView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem send_cut {v st i out j ok ops t k u}
    (tx : Transmit.Outcome v st i out j ok ops t)
    (pre : Transmit.Trail st k (Transmit.initial v i out) u)
    (origin : XSt) (ie : Bool) (d : Status) (r left : Nat) :
    Cut origin v ie st d i r out k left (send r u) ⟨u.reads,r,u.sent,Transmit.machine u⟩ := by
  obtain ⟨seen, wipe⟩ := send_view r u left
  obtain ⟨_, lo, hi, ⟨m, le, wire⟩, _⟩ := tx.cut pre.run
  obtain ⟨size, full, _, _, reads, _⟩ := tx.result
  have polls : ops.length + (if ok then 0 else 1) ≤ 35 := by
    split
    · omega
    · rename_i fail
      have ne := mt full.mpr fail
      have short : ops.length ≤ 34 := by omega
      omega
  refine ⟨seen, ⟨lo, Nat.le_trans hi ?_⟩, ⟨Nat.le_refl r, Nat.le_add_right r 17⟩,
    ⟨m, Nat.le_trans le size, wire⟩, ?_, wipe, ?_⟩
  · change j ≤ i + 52000000
    omega
  · exact fun p _ => congrFun pre.frame.2.2.1 p
  · intro s w g agree _
    exact emit (pre.causal.2.2 s agree) origin ie w g r

#print axioms send_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
