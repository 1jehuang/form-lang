import FormLang.Architecture.ServiceResidentCirculateChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

/-- Only earlier ACKs contribute to the channels at publication, even for a refused row. -/
theorem Chain.position (p : Chain ram origin h f u w n s es first x io rows out)
    {i : Nat} (ix : rows[i]? = some row) :
    row.io.sent = io.sent ++ ((es.take i).flatMap fun e => e.bytes h.nonce) ∧
    row.io.rx = io.rx+17*i ∧ io.reads + 52*i ≤ row.io.reads ∧
    row.io.reads ≤ io.reads+52000000*i ∧ row.first = (if i = 0 then first else false) := by
  induction p generalizing i with
  | done | full => simp at ix
  | refused =>
    cases i with
    | zero => simp at ix; subst row; simp
    | succ => simp at ix
  | more a _ ih =>
    cases i with
    | zero => simp at ix; subst row; simp
    | succ i =>
      rw [List.getElem?_cons_succ] at ix
      obtain ⟨sent, rx, lo, hi, flag⟩ := ih ix
      obtain ⟨_, _, tx, recv, _, lower, upper⟩ := a.job.observed a.exchange
      simp only [after] at sent rx lo hi tx recv lower upper
      refine ⟨?_, by omega, by omega, by omega, ?_⟩
      · simp [sent, tx]
      · simpa using flag

#print axioms Chain.position

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
