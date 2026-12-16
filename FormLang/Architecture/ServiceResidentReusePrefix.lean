import FormLang.Architecture.ServiceResidentReuseVisit

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

theorem Run.head {w ram h bs t u n x s y m rs} (r : Run w ram h bs t u n x s y m rs)
    {q p v out} (eq : w.front (opening h) = q ++ p)
    (live : Enroll.Fabric.execute x w.enter (fun _ => 0x21) (offered t.input w.tail) q =
      some (v,out)) :
    Outer.Trace ram (events q) (Enroll.Fabric.memory v) out ∧ ∃ rest, rs = out ++ rest := by
  refine ⟨Outer.atPrefix (Enroll.Fabric.contract r.boot) live, ?_⟩
  obtain ⟨front, _, _, back, run, _, _, replies⟩ := r.body
  rw [eq] at run
  obtain ⟨_, _, tail, pre, _, split⟩ := Enroll.Fabric.split run
  rw [live] at pre
  cases pre
  exact ⟨tail ++ back, by rw [replies, split, List.append_assoc]⟩

theorem Run.last {w ram h bs t u n x s y m rs} (r : Run w ram h bs t u n x s y m rs)
    {q p v mem out} (eq : w.back = q ++ p)
    (live : ServiceResidentBus.executeAt (state y) 0x1003da w.leave ServiceResidentBus.faithful q =
      some (v,mem,out)) :
    ∃ front rest, Outer.Trace ram (w.prior ++ events q) mem (front ++ out) ∧
      rs = front ++ out ++ rest := by
  obtain ⟨front, _, _, back, _, served, run, replies⟩ := r.body
  have trace := (served.terminal.cut live).2
  rw [w.order] at trace
  unfold ServiceResidentBus.executeAt at run live
  rw [eq, ServiceResidentBus.join, live] at run
  cases suffix : ServiceResidentBus.run resident ServiceResidentBus.faithful p v mem with
  | none => simp [suffix] at run
  | some z =>
    obtain ⟨_, _, rest⟩ := z
    simp [suffix] at run
    exact ⟨front, rest, trace, by rw [replies, ← run.2.2, List.append_assoc]⟩

#print axioms Run.head
#print axioms Run.last

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
