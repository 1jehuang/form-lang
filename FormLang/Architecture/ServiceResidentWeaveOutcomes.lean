import FormLang.Architecture.ServiceResidentWeaveSuccess
import FormLang.Architecture.ServiceResidentWeaveTimeout

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)
variable {ram mem : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o out x y w : XSt} {dev : Device} {b n k pc i j left : Nat}
  {tick : Tick} {a h e : Mark} {cl : SafeCall ram s c q next b u z o n}
variable {t : Action} {ps qs : List Action} {ds es : List Hardware.ServiceDma.Reply}
variable {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {nonce : Nat} {item : Sys.KResident.Entry} {rep : Resume.Report} {stop : XSt}
open ServicePilotRestoreRaw (raw)

/-- Matching device requests give matching replies and future probes even
 during a partial timeout scrub in the fixed resident projection. -/
theorem Exit.compare_timeout {ram' pulses' answers' nonce' rep' item' stop' read after ie r m ds'}
    (done : Exit (rep := rep) ram pulses answers nonce item job h y)
    (failed : Expiration.Shutdown ram' pulses' answers' nonce' item' rep' stop')
    (run : ServiceResidentBus.executeAt (raw stop' rep'.target.cpu.m.mem) 0x100629 ie read after =
      some (r,m,ds'))
    (same : Alike ram ram') (devices : Fence.requests pulses = Fence.requests (pulses' ++ after))
    (xs : List (Hardware.ServiceDma.Request reserved)) :
    answers = answers' ++ ds' ∧
    (Hardware.ServiceDma.run xs (bytes y)).2 = (Hardware.ServiceDma.run xs m).2 ∧
    Alike (Hardware.ServiceDma.run xs (bytes y)).1 (Hardware.ServiceDma.run xs m).1 :=
  done.probes.compare (Expiration.snapshot failed.reset run).probes same devices xs

#print axioms Exit.compare_timeout

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
