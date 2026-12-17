import FormLang.Architecture.ServiceResidentResumeTotal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}

theorem Idle.prior (idle : Idle (h := h) r u w irq) {q}
    (run : drive origin ie u w irq m (latch (Repeat.latch (Refill.latch
      (Notify.beginAt pub a.first (Echo.cursor a) a.out)))) = some q) :
    ∃ ph, q = .prior ph ∧ ¬ Final q ∧ Repeat.drive origin ie u w irq m
      (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph := by
  obtain ⟨_, _, old, ready, quiet⟩ := idle
  suffices ∃ ph, q = latch ph ∧ Repeat.drive origin ie u w irq m
      (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out))) = some ph by
    obtain ⟨ph, rfl, path⟩ := this
    obtain ⟨_, rfl, _, off, _⟩ := Repeat.blocked old ready quiet path
    exact ⟨_, rfl, fun fin => off fin.1, path⟩
  induction m generalizing q with
  | zero => exact ⟨_, (Option.some.inj run).symm, rfl⟩
  | succ m ih =>
    rw [drive_add] at run
    obtain ⟨p, prefixPath, step⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨ph, rfl, path⟩ := ih prefixPath
    obtain ⟨prev, rfl, _, _, _⟩ := Repeat.blocked old ready quiet path
    cases edge : Repeat.tick origin ie u w irq (.prior prev) with
    | none => simp [drive, latch, tick, edge] at step
    | some next =>
      refine ⟨next, ?_, Repeat.link path ?_⟩
      · simpa [drive, latch, tick, edge] using step.symm
      · rw [Repeat.drive, edge]
        rfl

#print axioms Idle.prior
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
