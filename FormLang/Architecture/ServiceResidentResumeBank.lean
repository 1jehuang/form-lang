import FormLang.Architecture.ServiceResidentResumeTotal
import FormLang.Architecture.ServiceResidentResumeWireCut
import FormLang.Architecture.ServiceResidentResumeAck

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

private theorem otherAccount {before after : Bank} {frame : Frame} {response i}
    (step : Sys.KServiceSession.Step before frame response after) (ne : i ≠ frame.owner) :
    after i = before i := by
  cases step with
  | malformed => rfl
  | decoded ok _ => simp only [Sys.KTrace.update, (Frame.bounds ok).1, ite_eq_right ne]

/-- The fixed 64-bit resident projection retains the charged bank through publication. -/
theorem Served.accounts {ram origin f h bank count v o a}
    (s : Served ram origin f h bank count v o a) :
    Sys.KServiceSession.Step a.before o.entry.frame o.entry.response a.after ∧
    Admission.Holds a.after a.charged ∧ Admission.Holds a.after a.pub ∧
    (∀ i, i < 16 → i ≠ o.entry.frame.owner → a.after i = bank i) := by
  have step := s.work.settled.post.ledger
  exact ⟨step, s.work.settled.entered.1, s.work.source.accounts,
    fun i hi ne => (otherAccount step ne).trans (s.banked i hi)⟩

#print axioms Served.accounts

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
