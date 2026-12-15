import FormLang.Architecture.ServiceResidentChargeState
import FormLang.Architecture.ServiceResidentChargeRead
import FormLang.Architecture.ServiceResidentChargeFrame
import FormLang.Architecture.ServiceResidentChargeIntake
import FormLang.Architecture.ServiceResidentChargeExchange
import FormLang.Architecture.ServiceResidentChargeEcho

/-! Align the bytes actually received with the last service state on every
post-READY refusal. The register and memory projections in a staged
failure may differ from that state, but cannot change a charged row. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

def Refused (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (es : List Entry) : Prop := ∃ v z w, At ram x f h es v ∧ Same v z ∧ Abort.Shutdown x v z w

private theorem whole_end (ok : Batch.Valid h s b) :
    entries h s (b.bytes ++ (play s b).acks h.nonce) = (play s b).entries := by
  simpa only [List.append_nil,empty (show readBatch h (play s b).after [] = none from rfl)]
    using whole ok []

theorem loss (p : Online ram x f h input output bs rs es s y k) (ok : Batch.Valid h s b)
    (a : Abort.Loss ram x f h es s y k b status i j xs) :
    Refused ram x f h (es ++ entries h s (Traffic.stream false xs)) := by
  cases a with
  | intake path _ ret =>
    rw [empty (intake ok path), List.append_nil]
    exact ⟨_,_,_,.boundary p,staged ok _ _,ret⟩
  | publication _ _ _ _ _ w =>
    obtain ⟨_,eq,bad⟩ := «partial» w
    rw [eq,stopped ok w.entries bad]
    exact ⟨_,_,_,.publication p ok w.entries w.state,Same.refl _,w.finish⟩
  | next _ path endAt =>
    obtain ⟨_,_,_,step,_,_,_,ret⟩ := endAt.endState
    rw [marker path, whole_end ok]
    exact ⟨_,_,_,.boundary (p.next step),Same.refl _,ret⟩

private theorem echoed (p : Online ram x f h input output bs rs es s y k) (ok : Batch.Valid h s b)
    (a : Abort.Failure ram x f h es s y k b wire pre e post bad v)
    (cut : ∃ t, Traffic.stream false xs = b.bytes ++ (pre.flatMap (Entry.ack h.nonce) ++ t) ∧
      ∀ rest, t ≠ e.ack h.nonce ++ rest) :
    Refused ram x f h (es ++ entries h s (Traffic.stream false xs)) := by
  obtain ⟨_,eq,miss⟩ := cut
  rw [eq,stopped ok a.trace.entries miss]
  exact ⟨_,_,_,.publication p ok a.trace.entries a.state,Same.refl _,a.finish⟩

theorem refused (p : Online ram x f h input output bs rs es s y k)
    (bad : Raw.Lost ram x f h es s y k status i j xs) :
    Refused ram x f h (es ++ entries h s (Traffic.stream false xs)) := by
  obtain ⟨_,_,_,_,m,r⟩ := bad
  cases r with
  | stop ret _ _ =>
    rw [empty (drain h m.run), List.append_nil]
    exact ⟨_,_,_,.boundary p,Same.refl _,ret⟩
  | mask fit off ret =>
    rw [empty (mask fit (mt (Raw.subset fit).mpr off) m.run), List.append_nil]
    exact ⟨_,_,_,.boundary p,denied _ _ _,ret⟩
  | size tooBig ret =>
    rw [empty (size tooBig m.run), List.append_nil]
    exact ⟨_,_,_,.boundary p,excessive tooBig _ _,ret⟩
  | interrupted ok _ err => exact loss p ok err
  | duringEcho ok a len cut =>
    obtain ⟨_,_,_,_,eq,rfl,_⟩ := cut
    exact echoed p ok a (during a.trace len eq)
  | echo ok a len =>
    rw [m.full rfl]
    exact echoed p ok a (full a.trace len)

#print axioms loss
#print axioms refused
end FormLang.Architecture.ServiceResident.Charge
