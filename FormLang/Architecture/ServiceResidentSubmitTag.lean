import FormLang.Architecture.ServiceResidentMaskDefs
import FormLang.Architecture.ServiceResidentPacked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Isa (getB putB)

-- Account for each replacement relative to the old word, including any high digits.
private theorem balance (w o v : Nat) :
    putB w o 1 v + getB w o 1 * 256^o = w + v % 256^1 * 256^o := by
  have h : getB w o 1 * 256^o ≤ w := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) (Nat.mul_div_le w _)
  unfold putB
  omega

private theorem commute (w p q a b : Nat) (ne : p ≠ q) :
    putB (putB w p 1 a) q 1 b = putB (putB w q 1 b) p 1 a := by
  have l := balance (putB w p 1 a) q b
  have r := balance (putB w q 1 b) p a
  rw [ServiceResidentPacked.getB_putB_ne _ _ _ _ ne.symm] at l
  rw [ServiceResidentPacked.getB_putB_ne _ _ _ _ ne] at r
  have := balance w p a
  have h := balance w q b
  omega

/-- Distinct byte addresses may still share a packed cell. -/
theorem store_move (x : XSt) (p q : Nat) (a b : UInt8) (ne : p ≠ q) :
    store (store x p a) q b = store (store x q b) p a := by
  refine congrArg (fun m => { x with m := { x.m with mem := m } })
    (show (store (store x p a) q b).m.mem = (store (store x q b) p a).m.mem from ?_)
  simp only [store, setM_mem]
  funext d
  by_cases eq : cell p = cell q
  · have off : p % 8 ≠ q % 8 := by unfold cell at eq; omega
    by_cases hd : d = cell q <;> simp [X86.upd, eq, hd, commute _ _ _ _ _ off]
  · by_cases hd : d = cell p <;> simp [X86.upd, hd, eq, Ne.symm eq]

private theorem publish (x : XSt) (p q : Nat) (bs : List UInt8) (lt : p < q) :
    store (write x q bs) p 1 = write (store x p 1) q bs := by
  induction bs generalizing x q with
  | nil => rfl
  | cons b bs ih =>
    rw [write, write, ih _ _ (by omega), store_move _ q p _ _ (by omega)]

/-- Tag-last publication agrees with the tag-first packed record. -/
theorem tag (x : XSt) (i : Nat) (bs : List UInt8) :
    store (write x (base i+1) (putPacket bs)) (base i) 1 = place x i bs :=
  publish x (base i) _ (putPacket bs) (Nat.lt_succ_self _)

#print axioms store_move
#print axioms tag
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
