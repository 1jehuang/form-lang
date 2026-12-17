import FormLang.Architecture.ServiceResidentRenewExpire
import FormLang.Architecture.ServiceResidentRenewExecute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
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

/-- Conversely, a terminal cut of the evaluator determines a real finite
cycle; a missing wake or an infinite idle prefix cannot fake one. -/
theorem observed (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (m : Literal x.m.mem) (ie : Bool) :
    Cycle r u w irq k b ↔ drive origin ie u w irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some b ∧ Notify.Final b := by
  refine ⟨fun h => h.execute ie, ?_⟩
  rintro ⟨run,stop⟩
  rcases total r m u w irq with ⟨n,q,p⟩ | ⟨_,_,old,a0,h⟩
  · obtain ⟨actual,term⟩ := p.execute ie
    have eq := (exact_time actual term k).2.1.mp ⟨b,run,stop⟩
    subst n
    cases Option.some.inj (actual.symm.trans run)
    exact p
  · exact (no_exit old a0 h ie run stop).elim

#print axioms observed

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
