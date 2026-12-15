import FormLang.Architecture.ServiceResidentRawChoice
import FormLang.Architecture.ServiceResidentRawNoBatch
import FormLang.Architecture.ServiceResidentRawNoEcho

/-! Outcomes of an unsuccessful command after a clean boundary. A successful
walk can be a failed command only at a completed, irreparable input field.
A failed walk includes the actual interrupted stage, not a future comparison. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

open ResidentPoll (Meter)

inductive Reason (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (h : Header) (es : List Entry) (s : State) (y : XSt) (k : Nat)
    (status : Status) (i j : Nat) (xs : List Op) : List Op → Bool → Prop where
  | stop (ret : Abort.Shutdown x y y (y.set 1 0))
      (site : xs.length < 2 ∨ Abort.Marked true (xs.length-2)) (bound : xs.length < 14) :
      Reason ram x f h es s y k status i j xs (Abort.drain s) false
  | mask {m : Nat} {pass : Bool} (fit : m < 2^16) (off : Abort.seed h.enabled m ≠ 0)
      (ret : let z := Abort.staged y ⟨m,[]⟩ xs.length; Abort.Shutdown x y z (z.set 1 0)) :
      Reason ram x f h es s y k status i j xs (masked m) pass
  | size {m ps lane len : _} {pass : Bool} (bad : Oversize h m ps lane len)
      (ret : let z := Abort.excessive y m ps lane len xs.length; Abort.Shutdown x y z (z.set 1 0)) :
      Reason ram x f h es s y k status i j xs (wide m ps len) pass
  | interrupted {b : Batch} {ops : List Op} (ok : Batch.Valid h s b)
      (source : ops = Traffic.turn h s b ∨ ∃ wire pre e post bad,
        ops = Abort.ops h s b wire ∧ Abort.Wire h s b wire pre e post bad ∧ 17 ≤ bad.length)
      (loss : Abort.Loss ram x f h es s y k b status i j xs) :
      Reason ram x f h es s y k status i j xs ops false
  | duringEcho {b wire pre e post bad v : _} (ok : Batch.Valid h s b)
      (a : Abort.Failure ram x f h es s y k b wire pre e post bad v)
      (len : 17 ≤ bad.length)
      (cut : ∃ m seen next left, Traffic.attempted h.nonce e bad = seen ++ next :: left ∧
        xs = Traffic.intake b ++ Traffic.exchange h.nonce pre ++ Traffic.send (e.bytes h.nonce) ++
          Traffic.receive seen ∧ Walk status i xs m true xs ∧
          Traffic.Poll status m (.rx next) j false ∧ Abort.Cause status false m j) :
      Reason ram x f h es s y k status i j xs (Abort.ops h s b wire) false
  | echo {b wire pre e post bad v : _} (ok : Batch.Valid h s b)
      (a : Abort.Failure ram x f h es s y k b wire pre e post bad v) (len : 17 ≤ bad.length) :
      Reason ram x f h es s y k status i j xs (Abort.ops h s b wire) true

theorem Reason.closed (r : Reason ram x f h es s y k status i j xs ops pass) :
    (∃ w, Abort.Rejected x w) ∧
    (pass = true → ∀ rest, readTurn h s (Traffic.stream false ops ++ rest) = none) := by
  cases r with
  | stop ret _ _ => exact ⟨⟨_,ret.rejected⟩,by simp⟩
  | mask fit off ret =>
    refine ⟨⟨_,ret.rejected⟩,fun _ rest => ?_⟩
    rw [mask_rx,readTurn,outside fit (mt (subset fit).mpr off)]; rfl
  | size bad ret =>
    refine ⟨⟨_,ret.rejected⟩,fun _ rest => ?_⟩
    rw [wide_rx,readTurn,bad.none]; rfl
  | interrupted _ _ loss => exact ⟨loss.rejected,by simp⟩
  | duringEcho _ a _ _ => exact ⟨⟨_,a.finish.rejected⟩,by simp⟩
  | echo ok a len => exact ⟨⟨_,a.finish.rejected⟩,fun _ => noEcho ok a.trace len⟩

def Lost (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (h : Header) (es : List Entry) (s : State) (y : XSt) (k : Nat)
    (status : Status) (i j : Nat) (xs : List Op) : Prop :=
  ∃ ops cap pass, cap ≤ 5165 ∧ Meter status i ops cap j pass xs ∧
    Reason ram x f h es s y k status i j xs ops pass

#print axioms Reason.closed
end FormLang.Architecture.ServiceResident.Raw
