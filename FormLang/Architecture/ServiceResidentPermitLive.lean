import FormLang.Architecture.ServiceResidentPermitDefs
import FormLang.Architecture.ServiceResidentPermitPassage
import FormLang.Architecture.ServiceResidentPermitReader

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

/-- The actual ACK witness may have a different clock and device tape.
It retains the very same publication as the ordered service. -/
theorem live (prior : Notify.Cycle r u w m (.send s)) : s.r15 = x.r 15 := by
  cases prior with
  | drain _ previous sent =>
    cases previous with
    | accepted _ linked step =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := linked
      cases sent with
      | sent out =>
        exact (next out).trans ((passage step).trans
          ((receipt p).trans (source p.sent.origin)))

/-- Recover the exact two reads and the particular mask-reader entry
from a new search. Use the actual address of the old reply, not an
existentially chosen input suffix. -/
theorem arrival (c : Renew.Cycle r u w irq k (Notify.post (.active q))) :
    ∃ m s lo, Notify.Cycle r u w m (.send s) ∧ Renew.Reader ram origin nonce e a bank s ∧
      Done.Choice u w irq s lo q ∧ Mask.pair w s ≠ 0 ∧
      k = m + Mask.acceptedCost (lo-s.reads) (q.reads-lo) := by
  generalize ending : Done.State.active q = last at c
  cases c with
  | wire => cases ending
  | @later m s h t prior rd decision =>
    cases decision with
    | refused _ _ ret => simp [Done.finalState,ret.pc] at ending
    | stop _ _ ret _ => simp [Done.finalState,ret.pc] at ending
    | search select nz pc =>
      simp [Done.finalState,pc] at ending
      subst q
      exact ⟨m,s,_,prior,rd,select,nz,by simp [Done.extra,pc]⟩

#print axioms live
#print axioms arrival

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
