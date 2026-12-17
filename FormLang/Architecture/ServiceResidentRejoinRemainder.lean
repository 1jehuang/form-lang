import FormLang.Architecture.ServiceResidentRejoinAgenda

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
open Sys.KReady.Progress (Call Drain maskFlag)
open Sys.KResident (History)
variable {ram : Bytes} {origin : XSt} {hdr : Sys.KResident.Header} {f : Controller.Inputs}
  {st d : ServicePilotWirePoll.Status} {i n k : Nat} {bank : Bank}

private theorem residualHistory {tail : List Entry} {e : Entry} {after : Bank} {m u}
    (hist : History i bank (e::tail) m u)
    (actual : Sys.KServiceSession.Step bank e.frame e.response after) :
    History e.number after tail m u := by
  cases hist with
  | @cons _ _ _ _ t _ _ _ step rest =>
    have eq : after = t := congrArg Prod.snd (actual.refines.trans step.refines.symm)
    rw [eq]
    exact rest

theorem Agenda.tail {tail : List Entry} (attempt : Circulate.Attempt ram origin hdr f st d i bank tail row)
    (agenda : Agenda i bank (row.entry::tail) k (row.input.r 13)) : Remaining row tail := by
  obtain ⟨_, _, hist⟩ := agenda.history
  obtain ⟨cs, last, run, order⟩ := agenda.drain
  cases cs with
  | nil => contradiction
  | cons c cs =>
    have fin := run.finished agenda.small
    have pick := fin.picked c (by simp)
    have mem : c.owner ∈ Sys.KReady.Progress.order 16 k (maskFlag (row.input.r 13)) := by
      rw [← fin.ordered, List.map_cons]; exact .head _
    have bound := (Sys.KReady.Progress.mem_order agenda.small).mp mem
    obtain ⟨owner, order⟩ := List.cons.inj order
    change row.entry.frame.owner = c.owner at owner
    refine ⟨⟨_, _, residualHistory hist attempt.ledger.1⟩, by rw [owner]; exact bound.1,
      cs, last, ⟨?_, run.2⟩, order⟩
    cases run.1 with
    | step _ _ rest =>
      rw [pick.cur, ← owner, ← attempt.scan.pick.mask, ← Scheduler.unmark_flags attempt.small] at rest
      exact rest

#print axioms Agenda.tail
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
