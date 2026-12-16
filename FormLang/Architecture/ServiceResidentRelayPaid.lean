import FormLang.Architecture.ServiceResidentRelayRows
import FormLang.Architecture.ServiceResidentRelayLimit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection, one pulse list suffices for the
charged delivery, including the overlaid sweep outcome and ordered replies. -/
theorem paid {ram c plan x inputs st d j h b bs t u n p lo hi}
    (boot : Startup.Run ram c plan x)
    (a : Submit.Delivery ram x inputs st d j h b bs t u n p lo hi)
    (irq : Mask.Supply) (en : Mask.Enough irq p.reads (lo-p.reads-1)) :
    ∃ s k y v, Mask.Continued ram x inputs st d j h (b::bs) t u n p lo hi irq s ∧
      Submit.Opening ram x h b st d s k ∧ Submit.Loaded ram x h b st d s k y v ∧
      Submit.Charge h b p lo hi k ∧ ∀ ie,
      Limit x ie st d irq (Submit.elapsed h b p lo hi k) (.active v) ∧
      ∀ q, ticks q = Submit.elapsed h b p lo hi k → let z := Nonce.Shared.traffic x q
        execute x ie st d irq q = some (.active (overlay z.1 v),z.2) ∧
        ∃ last cost, Submit.Served ram x inputs h b bs t u n st j
          (overlay z.1 y) (overlay z.1 v) last cost := by
  obtain ⟨s,k,y,v,cont,o,l,_,charge,go⟩ := a.advance irq en
  refine ⟨s,k,y,v,cont,o,l,charge,?_⟩
  intro ie
  let len := Enroll.price p.reads h + Mask.acceptedCost (lo-p.reads) (hi-lo)
  have path : launch x ie st d irq (Submit.elapsed h b p lo hi k) = some (.active v) := by
    have pre := initial boot (go ie).1.trace.actual
    have trail := l.path.path
    rw [cont.cursor] at trail
    unfold launch at pre ⊢
    rw [Submit.elapsed, cpu_add, pre, Option.bind_some, intake trail]
  have lim := limit boot path l.entry.2.1
  refine ⟨lim,?_⟩
  intro q time
  refine ⟨lim.finish q time,?_⟩
  change ticks q = len + Submit.price b hi k at time
  obtain ⟨front,rest,rfl,cut⟩ := ServiceResidentBus.split q len (by
    rw [time, Submit.price]; omega)
  rw [ticks_append, cut] at time
  exact (((go ie).2 front cut).2 _ (Nat.add_left_cancel time)).2.2

#print axioms paid

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
