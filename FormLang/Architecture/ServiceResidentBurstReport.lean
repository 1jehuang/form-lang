import FormLang.Architecture.ServiceResidentBurstFactor
import FormLang.Architecture.ServiceResidentBurstExterior
import FormLang.Architecture.ServiceResidentBurstSafety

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

/-- The quiet mark fixes all registers, flags, cache and translation state.
The exterior, including the last byte of any successful device write, is
computed independently of that mark. Prior replies are not discarded. -/
structure Report (ram : Bytes) (pulses : List ServiceResidentBus.Pulse)
    (answers : List Hardware.ServiceDma.Reply) (a h : Mark) (ps : List Action)
    (y : XSt) (ds : List Hardware.ServiceDma.Reply) : Prop where
  path : Line a h
  index : h.index = a.index + ticks ps
  actual : run ps a.pc a.cpu = some (h.pc,y,ds)
  cpu : y = put (Hardware.ServiceDma.run (requests ps) (bytes a.cpu)).1 h.cpu
  safe : Safe ram h.pc a.credit y
  inside : ∀ addr, reserved addr → bytes y addr = bytes h.cpu addr
  outside : Alike (Hardware.ServiceDma.run (Fence.requests pulses ++ requests ps) ram).1 (bytes y)
  replies : answers ++ ds = (Hardware.ServiceDma.run (Fence.requests pulses ++ requests ps) ram).2

theorem report (pre : Sound cl a) (seen : Probes ram pulses answers (bytes a.cpu))
    (path : Line a h) (ps : List Action) (count : ticks ps = h.index-a.index) :
    ∃ y ds, Report ram pulses answers a h ps y ds := by
  have result := live pre path ps count
  obtain ⟨outside,replies,ins⟩ := linked seen ps h.cpu
  refine ⟨_,_,path,?_,result,rfl,?_,ins,outside,replies⟩
  · have := path.order
    omega
  · rw [← path.credit]
    exact safe _ (pre.line path).1

#print axioms report

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
