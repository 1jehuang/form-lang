import FormLang.Architecture.ServiceResidentRenewCycle
import FormLang.Architecture.ServiceResidentRenewEdges
import FormLang.Architecture.ServiceResidentRenewInfinite
import FormLang.Architecture.ServiceResidentRenewExact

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
private theorem suffix {m} (p : Notify.Cycle r u w m (.send s))
    (a0 : Reader ram origin nonce e a bank s) (ie : Bool) (i : Nat) :
    drive origin ie u w irq (m+i) (Notify.beginAt v a.first (Echo.cursor a) a.out) =
      (Done.runAt origin ie u w irq i (Done.hand ie s)).map Notify.post := by
  obtain ⟨run, _⟩ := p.execute ie irq
  have prior := drive_prior run
  rw [hand a0.ready.start.pc ie] at prior
  change drive origin ie u w irq m (Notify.beginAt v a.first (Echo.cursor a) a.out) = _ at prior
  rw [drive_add, prior, Option.bind_some, post_run]

theorem sleeping {m} (p : Notify.Cycle r u w m (.send s))
    (a0 : Reader ram origin nonce e a bank s) (h : Mask.Forever u w irq s) (ie : Bool) (i : Nat) :
    ∃ q, drive origin ie u w irq (m+i) (Notify.beginAt v a.first (Echo.cursor a) a.out) =
      some (Notify.post (.active q)) ∧ Mask.Path u w irq i s q ∧ ¬ Done.Terminal (.active q) := by
  obtain ⟨q, run, rest⟩ := Renew.forever (x := origin) h ie i
  exact ⟨q, by rw [suffix p a0, run]; rfl, rest⟩

theorem halted {m h q} (p : Notify.Cycle r u w m (.send s))
    (a0 : Reader ram origin nonce e a bank s) (park : Mask.Stuck u w irq s h q) (ie : Bool) :
    drive origin ie u w irq (m+h) (Notify.beginAt v a.first (Echo.cursor a) a.out) =
      some (Notify.post (.active q)) ∧
    (∀ i, m+h < i → drive origin ie u w irq i (Notify.beginAt v a.first (Echo.cursor a) a.out) = none) ∧
    ¬ Done.Terminal (.active q) := by
  obtain ⟨run, stop, off⟩ := stuck (x := origin) park ie
  refine ⟨by rw [suffix p a0, run]; rfl, ?_, off⟩
  intro i hi
  rw [show i = m+(i-m) by omega, suffix p a0, stop _ (by omega)]
  rfl

theorem no_exit {m} (p : Notify.Cycle r u w m (.send s))
    (a0 : Reader ram origin nonce e a bank s)
    (h : Mask.Forever u w irq s ∨ ∃ i q, Mask.Stuck u w irq s i q) (ie : Bool)
    (ran : drive origin ie u w irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some b) :
    ¬ Notify.Final b := by
  intro fin
  rcases h with inf | ⟨i,q,park⟩
  · obtain ⟨_,run,_⟩ := sleeping p a0 inf ie (k+1)
    have := (exact_time ran fin (m+(k+1))).1.mp (by simp [run])
    omega
  · obtain ⟨run,stop,off⟩ := halted p a0 park ie
    have le := (exact_time ran fin (m+i)).1.mp (by simp [run])
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst k
      rw [run] at ran
      cases ran
      exact off fin
    · rw [stop k lt] at ran
      contradiction

#print axioms sleeping
#print axioms halted
#print axioms no_exit

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
