import FormLang.Architecture.ServiceResidentTransmit

/-! Word-mask arithmetic in the fixed 64-bit resident projection only. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

def sh (i : Nat) := 2^((i%2^32)%32)%2^32
def complement (w : Nat) := (2^32-1) ^^^ w
def update (m w : Nat) := m / 2^16 * 2^16 + (m%2^16 &&& w%2^16)

theorem change {m i : Nat} (fit : m < 2^16) (small : i < 16) :
    update m (complement (sh i)) = Scheduler.unmark m i := by
  have p : 2^i < 2^16 := Nat.pow_lt_pow_right (by decide) small
  unfold update complement sh Scheduler.unmark
  rw [Nat.div_eq_of_lt fit, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt (show i < 2^32 by omega), Nat.mod_eq_of_lt (show i < 32 by omega),
    Nat.mod_eq_of_lt (show 2^i < 2^32 by omega), Nat.xor_mod_two_pow, Nat.mod_eq_of_lt p]

theorem mask_test (m w : Nat) : (update m w)%2^16 = m%2^16 &&& w%2^16 := by
  unfold update
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide)))

#print axioms change
#print axioms mask_test
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
