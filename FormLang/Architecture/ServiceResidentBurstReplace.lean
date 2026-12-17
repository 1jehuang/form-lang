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
open BootByteWalk (readLE)

private theorem bound (m : Bytes) (a k : Nat) : readLE m a k < 256^k := by
  induction k generalizing a with
  | zero => simp [readLE]
  | succ k ih =>
    rw [readLE, Nat.pow_succ]
    have := ih (a+1)
    have := (m a).toNat_lt
    omega

theorem twice (m n : Bytes) (x : XSt) : put m (put n x) = put m x := by
  have h : merge m (merge n x.m.mem) = merge m x.m.mem := by
    funext a
    simp only [merge]
    split
    · rfl
    · have hw : word n a < 2^64 := bound n a 8
      omega
  simp only [put, machine, h]

theorem agree {m n : Bytes} (same : Alike m n) (x : XSt) : put n x = put m x := by
  have h : merge n x.m.mem = merge m x.m.mem := by
    funext a
    unfold merge
    split
    · rfl
    · have hw : word n a = word m a := by
        apply ServiceResidentDma.read_eq
        intro p lo hi
        apply same
        unfold reserved
        omega
      rw [hw]
  simp only [put, machine, h]

#print axioms twice
#print axioms agree

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
