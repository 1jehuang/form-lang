import FormLang.Architecture.ServiceResidentRejoinRemainder
import FormLang.Architecture.ServiceResidentRejoinSeed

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
variable {ram : Bytes} {origin : XSt} {hdr : Sys.KResident.Header} {f : Controller.Inputs}
  {st d : ServicePilotWirePoll.Status} {i n k : Nat} {bank : Bank} {tail : List Entry}
  {row : Circulate.Row} {rows : List Circulate.Row} {dst : Circulate.End}

private theorem inChain {first x io}
    (run : Circulate.Chain ram origin hdr f st d n bank tail first x io rows dst)
    (cursor : Nat) (plan : Agenda n bank tail cursor (x.r 13)) (hit : row ∈ rows) :
    ∃ j, Scheduled ram origin hdr f st d j row := by
  induction run generalizing cursor with
  | done | full => simp at hit
  | refused a _ =>
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨_,_,_,a,Agenda.tail a plan⟩
  | @more n s e es first x io c sel rep ticks z rest out a _ ih =>
    have remaining := Agenda.tail a plan
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨_,_,_,a,remaining⟩
    · apply ih e.frame.owner _ hit
      change Agenda (n+1) rep.after es e.frame.owner z.mask
      rw [(a.job.endpoint a.exchange a.small).1, ← a.number]
      exact remaining

private theorem inBatch {s v j b y}
    (run : Circulate.BatchRun ram origin hdr f k n bank s st d b j y v rows dst)
    (hit : row ∈ rows) : ∃ j, Scheduled ram origin hdr f st d j row :=
  inChain run.path _ (Agenda.first run) hit

private theorem inTurn {p irq a b result}
    (run : Roundtrip.Turn ram origin hdr f st d irq p rows a b result)
    (hit : row ∈ rows) : ∃ j, Scheduled ram origin hdr f st d j row := by
  cases run with
  | served _ r _ => exact inBatch r hit
  | _ => simp at hit

/-- The initial batch and every subsequent turn carry their own residual
plan. Match the global serial by index, not by owner or receipt value. -/
theorem indexed {ie irq pulses v batch s j t legs result}
    (run : Bootstrap.Run ram origin ie st d irq pulses v hdr batch s j t f rows dst legs result)
    (hit : (Fence.published rows legs)[i]? = some row) :
    Scheduled ram origin hdr f st d i row := by
  have found : ∃ j, Scheduled ram origin hdr f st d j row := by
    rcases List.mem_append.mp (List.mem_of_getElem? hit) with front | later
    · exact inBatch run.first front
    obtain ⟨leg,mem,there⟩ := List.mem_flatMap.mp later
    exact inTurn ((Fence.along run).legs leg mem).linked there
  obtain ⟨k,bank,tail,attempt,plan⟩ := found
  obtain ⟨_,_,_,same⟩ := Interrupt.indexed run hit
  have eq : k = i := Nat.add_right_cancel (attempt.number.symm.trans same.number)
  subst k
  exact ⟨_,_,attempt,plan⟩

#print axioms indexed

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
