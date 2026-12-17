import FormLang.Architecture.ServiceResidentRefusalLive
import FormLang.Architecture.ServiceResidentRefusalAgain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open ServiceResident.Abort (fail)

theorem Recovery.return_at {origin x st d i r out v} (a : Recovery origin x st d i r out v)
    (ie : Bool) (k : Nat) (le : k ≤ 9) :
    ∃ t, Mask.Trail st d k (entry (fail x) i r out) t ∧ Mask.Trail st d (9-k) t v ∧
      t.reads = i ∧ t.rx = r ∧ t.sent = out ∧
      ∀ (u w : Status) (g : Mask.Supply), run origin ie u w g (2+k) (.fault i r out ⟨0x11e77c,x⟩) =
        some (.post (Done.hand ie t)) := by
  obtain ⟨t,p,q⟩ := a.body.cut k le
  obtain ⟨lo,rx,sent,replay⟩ := Mask.run_effect p.run
  obtain ⟨hi,top,_⟩ := Mask.run_effect q.run
  rw [a.reads] at hi
  rw [a.rx] at top
  have reads : t.reads = i := Nat.le_antisymm hi lo
  have recv : t.rx = r := Nat.le_antisymm top rx
  refine ⟨t,p,q,reads,recv,sent,?_⟩
  intro u w g
  obtain ⟨y,path,_⟩ := (a.again u w).body.cut k le
  have same := replay u w (by rw [reads]; exact fun _ h l => (Nat.not_lt_of_ge h l).elim)
    (by rw [recv]; exact fun _ h l => (Nat.not_lt_of_ge h l).elim)
  have eq : y = t := Option.some.inj (path.run.symm.trans same)
  subst y
  exact link (back a.edge origin ie u w g i r out)
    (post (Done.active_run (Done.Flow.cpu (.cpu path)).run))

#print axioms Recovery.return_at

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
