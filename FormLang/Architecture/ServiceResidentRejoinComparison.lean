import FormLang.Architecture.ServiceResidentRejoinCaller
import FormLang.Architecture.ServiceResidentRejoinDelivered
import FormLang.Architecture.ServiceResidentRejoinLink

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
open ServicePilotNormal (Started guest)
open ServicePilotRetirement (Endpoint Completed)
variable {ram m : Bytes} {q : Request} {u v : St}
  {c next z o out x y w t : XSt} {dev : Device} {n k pc i j p : Nat}
  {item : Entry} {rep : Resume.Report} {h : Mark}

private theorem high {scratch : St} (m : Bytes) (stack : ServicePilotCallerFrame.Stack c)
    (a : Started resident q c scratch u) (b : Started resident q (put m c) scratch v)
    (p : Nat) (lo : 0x117000 ≤ p) :
    (put m (guest resident c u)).m.mem p = (guest resident (put m c) v).m.mem p := by
  rw [b.prepared.controller p lo, before m stack]
  have e : (guest resident c u).m.mem p = (ServicePilotCallerFrame.before c).m.mem p :=
    a.prepared.controller p lo
  simp only [put,Burst.machine,Burst.merge,e]

/-- Only the comparison index changes. Neither the pending guest CPU,
its final restore, the memory given to delivery, nor its return is changed. -/
theorem comparison {scratch last : St} {gf : Nat → Nat} {mem : Bytes}
    (stack : ServicePilotCallerFrame.Stack c)
    (a : Started resident q c scratch u) (b : Started resident q (put m c) scratch v)
    (ctx : ServicePilotRetirement.Context (put m (guest resident c u)))
    (ep : Endpoint resident q (put m (guest resident c u)) z)
    (done : Completed resident q (put m (guest resident c u)) z last mem gf y) :
    Endpoint resident q (guest resident (put m c) v) z ∧
      Completed resident q (guest resident (put m c) v) z last mem gf y := by
  have keep := high m stack a b
  have eq : (put m (guest resident c u)).m.cr3 = (guest resident (put m c) v).m.cr3 :=
    a.job.trans b.job.symm
  exact ⟨⟨ep.int,ep.ready,ep.stack,ep.cr3.trans eq,
      ep.root.trans (ctx.root.trans (eq.trans b.context.root.symm)),
      ep.peer.trans (ctx.peer.trans b.context.peer.symm),
      fun p lo => (ep.controller p lo).trans (keep p lo),ep.answer,ep.canonical⟩,
    retag done ctx keep⟩

#print axioms comparison

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
