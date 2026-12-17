import FormLang.Architecture.ServiceResidentRejoinFrame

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
variable {q : Request} {x c : XSt}

private theorem source (m : Bytes) (s : ServicePilotFrameMachine.Source resident x) :
    ServicePilotFrameMachine.Source resident (put m x) := by
  refine s.transport ?_ (word m x (by unfold reserved; decide))
  intro a ha
  have := ServicePilotTableRun.cell_range ha
  exact word m x (by unfold reserved; omega)

theorem ready (m : Bytes) (r : ServiceResidentStage.Ready x) :
    ServiceResidentStage.Ready (put m x) :=
  ⟨source m r.source, (word m x (by unfold reserved; decide)).trans r.peer,
    (word m x (by unfold reserved; decide)).trans r.vector, r.lo, r.hi, r.align⟩

theorem input (m : Bytes) (r : ServiceResidentStage.Handoff q x c) :
    ServicePilotNormal.Input resident q (put m c) := by
  have h := r.input
  refine ⟨source m h.loaded, (word m c (by unfold reserved; decide)).trans h.peer,
    (word m c (by unfold reserved; decide)).trans h.vector, 
    ⟨h.stack.room, h.stack.limit, h.stack.align⟩, h.small, h.arg, h.len, h.gas,
    h.source, ?_⟩
  intro j hj
  refine (word m c ?_).trans (h.payload j hj)
  change reserved (8 * c.r 6 + 8 * j)
  rw [r.pointer]
  have := h.small
  unfold reserved
  omega

#print axioms ready
#print axioms input

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
