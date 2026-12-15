import FormLang.Architecture.ServicePlatformDone

namespace FormLang.Architecture.ServicePlatformTerminalReply
open Backend.X64ShippedAccept
open Backend.X64StagedRun (wire)
open BootSerialReturn (S)

/-- Decode the exit status only from the final port event. -/
def release (u : S) : Option (Option UInt8 × Option UInt8) := do
  let some (.wr 0xf4 v) := u.log.getLast? | none
  ServiceCertificate.released staged (2 * v + 1) (ServicePortLog.writes u.log)

theorem exact {u : S} {a b : Option UInt8} :
    release u = some (a,b) ↔ u.log.getLast? = some (.wr 0xf4 16) ∧
      ServicePortLog.writes u.log = wire ∧ a = some 42 ∧ b = some 255 := by
  unfold release
  split
  · rename_i v h
    rw [ServicePlatformRun.release, h]
    simp
    intros
    omega
  · simp_all

theorem accepted {B lsr j r u} {p : ServiceRun.Pair staged B lsr}
    (d : ServicePlatformDone.Report p j r u) :
    release u = some (some 42,some 255) :=
  exact.mpr ⟨d.event,d.written,rfl,rfl⟩

theorem earlier {B lsr j r u} {p : ServiceRun.Pair staged B lsr}
    (d : ServicePlatformDone.Report p j r u) {i v}
    (pre : ServicePlatformDoneStep.Path lsr (ServicePlatformDoneLive.start r) v i)
    (lt : i < ServicePlatformDone.fuel p j) : release v = none := by
  cases h : release v with
  | none => rfl
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have uart := (d.before i lt v pre).1 _ (List.mem_of_getLast? (exact.mp h).1)
    simp at uart

#print axioms exact
#print axioms accepted
#print axioms earlier
end FormLang.Architecture.ServicePlatformTerminalReply
