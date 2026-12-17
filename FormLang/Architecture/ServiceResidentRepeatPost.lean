import FormLang.Architecture.ServiceResidentRepeatBatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}

theorem Played.post (p : Played ram origin h i count bank y b f r last xs control service) :
    Controller.Live ram h.nonce (count+b.submitted.length)
      (Sys.KResident.bank (play (snapshot i count bank) b).after.accounts) [] last ∧
    Scheduler.Table last (Sys.Kernel.rec (play (snapshot i count bank) b).after.cursor) 0 ∧
    (play (snapshot i count bank) b).after.cursor < 16 ∧
    r.hits.length = b.submitted.length ∧ counter last ≤ count+b.submitted.length ∧
    Issue.Kept origin last := by
  obtain ⟨steps,cur,bound⟩ := (drain_play (s := snapshot i count bank) (b := b)
    p.cursor p.drain).2.2.2
  have path := p.path
  rw [p.sequence] at path
  refine ⟨path.live, ?_, bound, ?_, path.count, path.kept⟩
  · rw [← cur]; exact path.table
  · exact Nat.add_left_cancel (show count + r.hits.length = count + b.submitted.length from steps.symm.trans p.sequence)

#print axioms Played.post

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
