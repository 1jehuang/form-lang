import FormLang.Architecture.ServiceResidentBurstReadback
import FormLang.Architecture.ServiceResidentBurstUnpack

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

theorem writeback (r : Hardware.ServiceDma.Request reserved) (x : XSt) :
    let m := (Hardware.ServiceDma.step r (bytes x)).1
    bytes (put m x) = m ∧ (m = bytes x → put m x = x) := by
  intro m
  constructor
  · funext a
    by_cases h : reserved a
    · exact (internal m x h).trans (Hardware.ServiceDma.preserved
        (protectedByte := reserved) (before := bytes x) (after := m) ⟨[r], rfl⟩ a h).symm
    · exact external m x h
  · intro eq
    rw [eq, put_self]

theorem devices (m : Bytes) (x : XSt) (r : Hardware.ServiceDma.Request reserved) :
    let d := Hardware.ServiceDma.step r (bytes (put m x))
    let e := Hardware.ServiceDma.step r m
    Alike e.1 d.1 ∧ d.2 = e.2 := by
  have a : Alike m (bytes (put m x)) := fun _ h => external m x h
  obtain ⟨same, replies, _⟩ := a.traffic [r]
  exact ⟨same, (List.cons.inj replies).1⟩

#print axioms writeback
#print axioms devices
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
