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
variable {a : Nat}

theorem internal (m : Bytes) (x : XSt) (h : reserved a) : bytes (put m x) a = bytes x a := by
  have hc : reserved (cell a) := by unfold reserved at *; unfold cell; omega
  unfold bytes Scrub.Low.byte
  simp only [put, machine, inside m _ hc]

private theorem low (q w j : Nat) (hj : j < 8) :
    (q * 2^64 + w) / 256^j % 256 = w / 256^j % 256 := by
  have fac : 2^64 = 256^j * (256 * 256^(7-j)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, show j + (7-j+1) = 8 by omega]
  rw [fac, Nat.add_comm, Nat.mul_left_comm q, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.mul_left_comm q, Nat.add_mul_mod_self_left]

theorem external (m : Bytes) (x : XSt) (h : ¬ reserved a) : bytes (put m x) a = m a := by
  have hc : ¬ ((0x100000 ≤ cell a ∧ cell a < 0x800000) ∨ cell a % 8 ≠ 0) := by
    unfold reserved at h
    unfold cell
    omega
  have eq := ServicePlatformInitBytes.readback m {x with m.mem := word m} a rfl
  unfold bytes Scrub.Low.byte Isa.getB
  simp only [put, machine, merge, ite_eq_right hc, Nat.pow_one]
  rw [low _ _ _ (Nat.mod_lt _ (by decide))]
  exact eq

#print axioms internal
#print axioms external
end FormLang.Architecture.ServiceResidentWitnessElf.Burst
