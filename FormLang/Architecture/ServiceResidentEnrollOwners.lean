import FormLang.Architecture.ServiceResidentTrafficPoll
import FormLang.Sys.KResidentFraming

/-! Enabled owners in the fixed 64-bit resident projection, not hardware or C reachability. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress

def remaining (m i : Nat) := (List.range' i (16-i)).filter fun k => maskFlag m k != 0

def testBit (m i : Nat) : Bool := (((m % 2^32) >>> (i%32)) &&& 1) != 0

theorem initial (m : Nat) : remaining m 0 = owners m := by
  rw [owners, List.range_eq_range']
  rfl

theorem last (m : Nat) : remaining m 16 = [] := by
  rfl

theorem choose {m i : Nat} (fit : m < 2^16) (lt : i < 16) :
    remaining m i = if testBit m i then i :: remaining m (i+1) else remaining m (i+1) := by
  unfold remaining testBit maskFlag
  rw [show 16-i = 16-(i+1)+1 by omega, List.range'_succ, List.filter_cons,
    Nat.mod_eq_of_lt (show m < 2^32 by omega), Nat.mod_eq_of_lt (show i < 32 by omega)]

theorem size {m i : Nat} {ps : Store} (ids : ps.map Prod.fst = remaining m i) :
    ps.length ≤ 16-i := by
  rw [← List.length_map (f := Prod.fst), ids, remaining]
  apply Nat.le_trans (List.length_filter_le _ _)
  simp

theorem below {m i : Nat} {ps : Store} (ids : ps.map Prod.fst = remaining m i) :
    ∀ p ∈ ps, p.1 < 16 := by
  intro p hp
  have h := List.mem_map_of_mem (f := Prod.fst) hp
  rw [ids, remaining, List.mem_filter, List.mem_range'_1] at h
  omega

#print axioms initial
#print axioms last
#print axioms choose
#print axioms size
#print axioms below

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
