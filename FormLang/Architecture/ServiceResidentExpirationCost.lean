import FormLang.Architecture.ServiceResidentExpirationOrigin

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64
open Sys.KService (Request Bank)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotLiveDecode (bytes)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickReplay (Segment)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open ServicePilotTickPrefix (One Two)
open ServicePilotTickPoint (Point)
open ServiceResidentWipe (Cleared wipe)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open Preemption (Device Template)
open Fence (Outside Alike Probes)

private theorem decodedPrice (grant : Sys.KServiceRecovery.Job) : Packet.charge grant.f = 27 := by
  obtain ⟨_, valid, packet⟩ := Sys.KService.Wire.decode_iff.mp grant.decoded
  have bound := valid.2
  unfold Packet.charge
  rw [← packet]
  let n := grant.q.code.length
  change (if n + 12 < 12 then 15 else if (UInt8.ofNat n).toNat +
    256 * (UInt8.ofNat (n / 256)).toNat ≠ n + 12 - 12 then 24 else 27) = 27
  have size : (UInt8.ofNat n).toNat + 256 * (UInt8.ofNat (n / 256)).toNat = n + 12 - 12 := by
    change n % 256 + 256 * (n / 256 % 256) = n + 12 - 12
    omega
  rw [ite_eq_right (by omega), ite_eq_right (fun h => h size)]

variable {ram : Bytes} {origin : XSt} {st data : ServicePilotWirePoll.Status}
  {header : Sys.KResident.Header} {i : Nat} {f : Controller.Inputs}
  {rows : List Circulate.Row} {legs : List Roundtrip.Leg} {row : Circulate.Row}
  {old fresh : Sys.KResident.Review.Book} {bs : List Sys.KResident.Batch}
  {grant : Sys.KServiceRecovery.Job}

/-- Decision ticks in the fixed 64-bit resident projection. -/
theorem fees (auth : Conform.Authorized ram origin header f st data old fresh bs
    (Bootstrap.log rows legs) i row.entry row grant) :
    Repeat.toll row.sel row.entry = if grant.q.cancel then 107 else 110 := by
  obtain ⟨epoch, live, fuel⟩ := grant.ready
  unfold Repeat.toll Issue.ticks Issue.current
  rw [auth.selected, auth.packet, decodedPrice, grant.decoded, Issue.charge, Issue.cost,
    epoch, ite_eq_right (Nat.ne_of_lt live), ite_eq_right (fun h => h rfl)]
  cases h : grant.q.cancel
  · simp [Sys.KServiceRecovery.price, h] at fuel
    simp [Nat.not_lt.mpr fuel]
  · rfl

#print axioms fees
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
