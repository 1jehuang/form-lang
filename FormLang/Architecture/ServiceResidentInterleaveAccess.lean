import FormLang.Architecture.ServiceResidentInterleaveNext

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Every admitted CPU fetch after READY carries its actual memory
obligations. A missing IRQ or an exhausted instruction path is explicit. -/
def Covered (s : S) := Mask.Access s ∨ Done.Access s ∨ Mask.Parked s

variable {s t : S} {n : Nat} {st d : Status} {f : Mask.Supply}

private theorem maskCover (p : Mask.Path st d f n s t) (pos : 0 < n) : Covered s := by
  induction p with
  | @cpu n s t h => cases n with
    | zero => contradiction
    | succ => exact .inl h.1
  | irq pc sp i m call _ _ => exact .inr (.inr ⟨pc,sp,i,m,call⟩)
  | @join k s u j v a _ left right =>
    cases k with
    | succ => exact left (by omega)
    | zero =>
      have eq : s = u := Option.some.inj a.run
      subst u
      exact right (by omega)

private theorem cover (p : Flow st d f n s t) (pos : 0 < n) : Covered s := by
  induction p with
  | cpu h => exact maskCover h pos
  | @tx n s t h => cases n with
    | zero => contradiction
    | succ => exact .inr (.inl h.1)
  | @join k s u j v a _ left right =>
    cases k with
    | succ => exact left (by omega)
    | zero =>
      have eq : s = u := Option.some.inj a.run
      subst u
      exact right (by omega)

theorem covered {ram x h} (a : Entry ram x h s) (p : drive st d f n s = some t) :
    endPC t.pc ∨ Covered t := by
  rcases Bus.next a p with exit | park | ⟨u,path⟩
  · exact .inl exit
  · exact .inr (.inr (.inr park))
  · exact .inr (cover path (by decide))

#print axioms covered

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
