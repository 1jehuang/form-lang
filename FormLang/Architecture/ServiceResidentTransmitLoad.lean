import FormLang.Architecture.ServiceResidentTransmitCursor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {w : Field} {v : XSt} {c : Core} {k a : Nat}

/-- The instruction first advances the pointer, then loads at displacement
-1. The load is at precisely the touched address, even for the last byte. -/
theorem Cursor.load (r : Cursor w v c k) (wide : w.size = 8) (lt : k < w.size)
    (pos : a = w.addr v+k) :
    (a+1)%2^64 = a+1 ∧ Enroll.prev ((a+1)%2^64) = a ∧
    Allowed c.base (Enroll.prev ((a+1)%2^64)) ∧
    Prime.image c.base.m.mem (Enroll.prev ((a+1)%2^64)) = symbol w v k ∧
    ((a+1)%2^64 == w.addr v+8) = decide (k+1 = w.size) := by
  obtain ⟨ok,val⟩ := w.load v wide (by omega : k < 8) r.small
  have width : a+1 < 2^64 := by
    unfold Allowed at ok
    omega
  have inc := Nat.mod_eq_of_lt width
  have addr : Enroll.prev ((a+1)%2^64) = a := by
    unfold Enroll.prev
    rw [inc, show a+1+2^64-1 = a+2^64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : a < 2^64)]
  refine ⟨inc,addr,?_,?_,?_⟩
  · unfold Allowed
    rw [addr,pos,r.regs]
    exact ok
  · rw [addr,pos,r.mem]
    exact val
  · rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,inc,pos,wide,Nat.add_assoc,
      Nat.add_left_cancel_iff]

theorem Ready.data (r : Ready v c) : c.base.r 12 % 2^32 = 0x3f8 := by
  rw [r.ports.2]

theorem Ready.output (r : Ready v c) : (c.base.r 12 % 2^32 % 65536 == 0x3f8) = true := by
  rw [r.data]; rfl

theorem narrow (b : UInt8) : b.toNat.toUInt8 = b := by
  have h := Hello.low 0 b
  simp only [Hello.sampled, Nat.zero_div, Nat.zero_mul, Nat.zero_add] at h
  exact h

#print axioms Cursor.load
#print axioms Ready.data
#print axioms Ready.output
#print axioms narrow

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
