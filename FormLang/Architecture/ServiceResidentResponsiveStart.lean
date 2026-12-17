import FormLang.Architecture.ServiceResidentResponsiveDecide
import FormLang.Architecture.ServiceResidentResponsiveStall

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {cap : Nat}

/-- Use the raw classifier's own READY cut. A failed receipt has already
finished the wipe. With READY, the only two nonterminal alternatives are
incompatible with the supplied observations at this very reader. -/
theorem linked {ops tag} (boot : Startup.Run ram cpu plan x)
    (r : Done.Linked ram x st d j ops tag) (a : ResponsiveInput st irq) (ie : Bool) :
    ∃ n t, Frontier ram x ie st d irq n t := by
  rcases r with ⟨n,t,bad,endAt⟩ | ⟨_,s,_,start,_,_,_,entry,outcome⟩
  · obtain ⟨_,_,clean,out,_⟩ := bad.observed
    have path : Relay.End ram x ie st d irq n (.before t) := by
      apply Relay.End.prior (ok := false) (endAt ie irq)
      rw [Done.Bus.output,clean]
      exact out
    refine ⟨_,_,path,Relay.completed boot path,?_⟩
    intro cap _
    have m := bad.limit
    unfold initialLimit
    omega
  rcases outcome irq with ⟨idle,_⟩ | ⟨_,_,miss,_⟩ | ⟨_,_,choice,_⟩
  · obtain ⟨n,h⟩ := a.eventual s.reads
    exact False.elim (h (idle.quiet n))
  · exact False.elim (awake a entry.start miss)
  · exact decide_at boot start choice ie

/-- No approval, request, UART success or fixed upper bound on waits is
assumed. The response condition rules out a wait, not an error return. -/
theorem first (boot : Startup.Run ram cpu plan x) (a : ResponsiveInput st irq)
    (ie : Bool) (d : Status) : ∃ n t, Frontier ram x ie st d irq n t := by
  obtain ⟨_,_,_,r⟩ := ServiceResident.Raw.run boot.armed
    (fun _ => ⟨plan.scratch,plan.flags,fun _ => .quiet⟩) st d 0 (by decide)
  have set := Prime.setup boot
  exact linked boot (Done.linked boot (Enroll.linked boot set r (Nonce.linked boot set r))) a ie

#print axioms linked
#print axioms first

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
