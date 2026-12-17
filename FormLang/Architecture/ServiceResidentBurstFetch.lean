import FormLang.Architecture.ServiceResidentBurstDefs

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

open ServicePilotLoadedText

theorem decode (m : Bytes) (x : XSt) {pc : Nat} (lo : 0x200030 ≤ pc) :
    decodeAt (bytes (put m x)) pc = decodeAt (bytes x) pc := by
  have w : window (bytes (put m x)) pc 0x2001a2 = window (bytes x) pc 0x2001a2 := by
    unfold window
    apply congrArg List.ofFn
    funext j
    simp only [bytes, Scrub.Low.byte, put, machine]
    rw [inside]
    unfold reserved
    unfold cell
    omega
  unfold decodeAt
  rw [w]

theorem branch (m : Bytes) (x : XSt) (op : XInstr) (next : Int) :
    Guest.Fetch.byteNext next (put m x) op = Guest.Fetch.byteNext next x op := by
  cases op <;> rfl

#print axioms decode
#print axioms branch

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
