import FormLang.Architecture.ServiceResidentSubmitOpening
import FormLang.Architecture.ServiceResidentDeclineSlice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
/-- A short receive prefix contains either fewer than two length bytes
or a bounded length and strictly less than that many payload bytes. -/
def Short (xs : Bytes) : Prop :=
  xs.length < 2 ∨ ∃ n ys, n ≤ 268 ∧ ys.length < n ∧ xs = putLE 2 n ++ ys

/-- A row was not published. Only the successfully sampled data are in
xs. The final failed status probe does not sample the offered byte. -/
inductive Halt (st : Status) (i j : Nat) : Bytes → Prop where
  | poll {xs k v} (short : Short xs) (w : Walk st i (receive xs) k true (receive xs))
      (p : Poll st k (.rx v) j false) : Halt st i j xs
  | wide {n : Nat} (large : 268 < n) (width : n < 2^16)
      (w : Walk st i (receive (putLE 2 n)) j true (receive (putLE 2 n))) : Halt st i j (putLE 2 n)

/-- A legal owner order up to and including the next selected row. The
witness for the remaining rows only establishes the shape of the mask.
No condition is placed on unconsumed data or subsequent status samples. -/
structure Fault (h : Header) (m : Nat) (st d : Status) (i r j : Nat)
    (ps : List (Nat × Bytes)) (lane : Nat) (xs : Bytes) : Prop where
  order : ∃ bs tail, Batch.Valid h h.start ⟨m,ps ++ (lane,bs)::tail⟩
  polls : ∃ k, Walk st i (receive (packets ps)) k true (receive (packets ps)) ∧ Halt st k j xs
  input : Follows d r (receive (packets ps ++ xs))

#print axioms Short
#print axioms Halt
#print axioms Fault

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
