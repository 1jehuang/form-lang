import FormLang.Architecture.ServiceResidentSubmitOverlay
import FormLang.Architecture.ServiceResidentSubmitMixed
import FormLang.Architecture.ServiceResidentSubmitWindow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)
variable {st d : Status} {n : Nat} {s t : S} {m : BootByteWalk.Bytes}

private theorem over (s : S) (h : ServiceResidentPages.Ready resident m) (e : ServiceResidentDma.Event) :
    let a := ServiceResidentDma.run resident [e] (Prime.image (overlay m s).base.m.mem)
    let b := ServiceResidentDma.run resident [e] m
    overlay a.1 (overlay m s) = overlay b.1 s ∧ a.2 = b.2 := by
  intro a b
  simp only [a,b,image,Nonce.Shared.commute _ h,twice,absorb,and_self]

/-- Under a complete instruction trail, arbitrary event interleaving
commutes with CPU execution. This equality includes fetch after stores,
terminal stalls, excess CPU ticks and events after the last instruction. -/
theorem factor (p : Trail st d n s t) (last : stopped t.pc)
    (ready : ServiceResidentPages.Ready resident m) (q : List Pulse) :
    mixed st d q (overlay m s) = (run st d (ticks q) s).map
      (merge (ServiceResidentDma.run resident (events q) m)) := by
  induction q generalizing m n s with
  | nil => rfl
  | cons e q ih =>
    cases e with
    | cpu =>
      cases n with
      | zero =>
        change s = t at p
        subst s
        have stuck : step st d (overlay m t) = none := by
          rw [step,ite_eq_left (show stopped (overlay m t).pc from last)]
        have ended : step st d t = none := by rw [step,ite_eq_left last]
        rw [mixed,ticks,run,stuck,ended]
        rfl
      | succ n =>
        obtain ⟨a,u,h,tr⟩ := p
        rw [mixed,ticks,events,run,step_overlay a,h]
        exact ih tr ready
    | io e =>
      obtain ⟨state,rs⟩ := over s ready e
      have r := (ServiceResidentDma.history ready [e]).1
      have seq : events (.io e :: q) = [e] ++ events q := rfl
      rw [mixed,ticks,seq,ServiceResidentDma.run_append]
      dsimp only
      rw [state,rs,ih p r]
      cases run st d (ticks q) s <;> rfl

#print axioms factor

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
