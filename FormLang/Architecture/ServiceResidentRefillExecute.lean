import FormLang.Architecture.ServiceResidentRefillOutcome
import FormLang.Architecture.ServiceResidentRefillRejectRun
import FormLang.Architecture.ServiceResidentRefillExact
import FormLang.Architecture.ServiceResidentRefillEdges

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {z : Done.State} {ie : Bool} {irq : Mask.Supply}

theorem Outcome.execute (p : Outcome ram origin h i count bank s u w m z)
    (ie : Bool) (irq : Mask.Supply) :
    Relay.cpu origin ie u w irq m (.active s) = some z ∧ Relay.Terminal z := by
  cases p with
  | probe loaded =>
    exact ⟨Relay.intake loaded.scan.path.path origin ie irq,loaded.scan.entry.2.1⟩
  | abort _ bad =>
    obtain ⟨run,stop,_⟩ := decline (ie := ie) (irq := irq) bad
    exact ⟨run,stop⟩

/-- No parser prediction or preselected endpoint is assumed. -/
theorem Start.observed (p : Start ram origin h i count bank s) (ie : Bool) (irq : Mask.Supply) :
    Outcome ram origin h i count bank s u w m z ↔
      Relay.cpu origin ie u w irq m (.active s) = some z ∧ Relay.Terminal z := by
  refine ⟨fun o => o.execute ie irq, ?_⟩
  rintro ⟨run,stop⟩
  obtain ⟨n,t,o⟩ := p.total u w
  obtain ⟨path,out⟩ := o.execute ie irq
  have eq := (Relay.first path out).1 m |>.mp ⟨z,run,stop⟩
  subst n
  cases Option.some.inj (path.symm.trans run)
  exact o

section
variable {f st d l ops x e a pub fs t n endz} {c : Call}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n endz}
variable {ph : Phase}

theorem Cycle.execute (p : Cycle (h := h) r u w irq m ph) (ie : Bool) :
    drive origin ie u w irq m (latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)) = some ph ∧ Final ph := by
  cases p with
  | prior ending =>
    obtain ⟨path,out⟩ := ending.execute ie
    exact ⟨Refill.prior path,out,rfl⟩
  | refill admission o =>
    obtain ⟨path,stop⟩ := admission.cycle.execute ie
    have front := Refill.prior path
    rw [hand (s := _) stop] at front
    obtain ⟨cpu,out⟩ := o.execute ie irq
    exact ⟨append front (by rw [read_eq,cpu]; rfl),out⟩
end

#print axioms Outcome.execute
#print axioms Start.observed
#print axioms Cycle.execute

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
