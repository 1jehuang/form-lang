import FormLang.Architecture.ServiceResidentBurstReport
import FormLang.Architecture.ServiceResidentBurstClock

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
open Sys.KService (Request)
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall entryState attempt Private)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick)
open Preemption (Device)
open ServicePilotLoadedText (decodeAt)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
private theorem reply_count (rs : List (Hardware.ServiceDma.Request reserved)) (m : Bytes) :
    (Hardware.ServiceDma.run rs m).2.length = rs.length := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih => simp only [Hardware.ServiceDma.run, List.length_cons, ih]

/-- Only CPU actions spend the remaining instruction budget. -/
theorem Report.volume {ps y ds} (r : Report ram pulses answers a h ps y ds) (pre : Sound cl a) :
    ds.length = (requests ps).length ∧ ps.length = ticks ps + ds.length ∧
    h.index ≤ n ∧ ps.length ≤ n - a.index + ds.length := by
  have idx := r.index
  have replay := live pre r.path ps (by omega)
  have eq := Option.some.inj (r.actual.symm.trans replay)
  have count : ds.length = (requests ps).length :=
    (congrArg (fun v : Result => v.2.2.length) eq).trans (reply_count _ _)
  have bound := (pre.line r.path).1.remaining.1
  have total := length ps
  exact ⟨count, by omega, bound, by omega⟩

#print axioms Report.volume

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
