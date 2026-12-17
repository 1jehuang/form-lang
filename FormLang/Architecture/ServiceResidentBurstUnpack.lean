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

private theorem slice (x : XSt) {a : Nat} (ha : a % 8 = 0) (i n : Nat) (h : i+n ≤ 8) :
    BootByteWalk.readLE (bytes x) (a+i) n = x.m.mem a / 256^i % 256^n := by
  induction n generalizing i with
  | zero => simp [BootByteWalk.readLE, Nat.mod_one]
  | succ n ih =>
    rw [BootByteWalk.readLE, Nat.add_assoc, ih (i+1) (by omega)]
    unfold bytes Scrub.Low.byte Isa.getB
    rw [show cell (a+i) = a by unfold cell; omega, show (a+i)%8 = i by omega,
      UInt8.toNat_ofNat', Nat.pow_one, Nat.mod_mod, Nat.pow_succ 256 i,
      ← Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mod_mul]

theorem unpack (x : XSt) {a : Nat} (ha : a % 8 = 0) : word (bytes x) a = x.m.mem a % 2^64 := by
  simpa only [word, Nat.add_zero, show 256^8 = 2^64 by decide, Nat.pow_zero, Nat.div_one] using slice x ha 0 8 (by decide)

theorem put_self (x : XSt) : put (bytes x) x = x := by
  have same : merge (bytes x) x.m.mem = x.m.mem := by
    funext a
    unfold merge
    split
    · rfl
    · next h =>
      rw [unpack x (by omega), Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  unfold put machine
  rw [same]

#print axioms unpack
#print axioms put_self

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
