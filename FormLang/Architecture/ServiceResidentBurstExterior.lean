import FormLang.Architecture.ServiceResidentBurstRun
import FormLang.Architecture.ServiceResidentBurstReadback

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

variable {ram : Bytes} {x : XSt} {pulses : List ServiceResidentBus.Pulse}
  {answers : List Hardware.ServiceDma.Reply}

theorem linked (seen : Probes ram pulses answers (bytes x)) (ps : List Action) (y : XSt) :
    let io := Hardware.ServiceDma.run (requests ps) (bytes x)
    let hist := Hardware.ServiceDma.run (Fence.requests pulses ++ requests ps) ram
    Alike hist.1 (bytes (put io.1 y)) ∧ answers ++ io.2 = hist.2 ∧
      ∀ p, reserved p → bytes (put io.1 y) p = bytes y p := by
  intro io hist
  obtain ⟨outside, replies, _⟩ := seen.test (requests ps)
  exact ⟨fun p hp => (external io.1 y hp).trans (outside p hp), replies,
    fun _ hp => internal io.1 y hp⟩

#print axioms linked
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
