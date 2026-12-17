import FormLang.Architecture.ServiceResidentRenewCycle
import FormLang.Architecture.ServiceResidentRenewState

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}

theorem Cycle.search {q} (h : Cycle r u w irq k (Notify.post (.active q))) :
    ∃ m s, Notify.Cycle r u w m (.send s) ∧ Reader ram origin nonce e a bank s ∧ Mask.Selected w s q ∧ Mask.pair w s ≠ 0 ∧
    q.sent = a.out ++ e.bytes nonce ++ Notify.payload e.number ∧ q.rx = Echo.cursor a + 19 ∧
    Controller.Live ram nonce e.number bank [] (machine q) ∧
    Scheduler.Table (machine q) (Sys.Kernel.rec e.frame.owner) 0 ∧ Controller.CleanStage (machine q) := by
  generalize terminal : Notify.post (.active q) = last at h
  cases h with
  | wire _ => cases terminal
  | later next rd dec =>
    unfold Done.finalState at terminal
    split at terminal
    · cases terminal
    · rename_i notDone
      cases terminal
      obtain ⟨sel,nz,out⟩ := dec.result.1 (dec.clock.done.resolve_left notDone)
      exact ⟨_,_,next,rd,sel,nz,out.trans rd.sent,by rw [sel.count,rd.rx],
        remains rd.live rd.table rd.clean dec.clock.path.effect.1 sel.stack⟩

#print axioms Cycle.search

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
