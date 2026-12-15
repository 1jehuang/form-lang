import FormLang.Architecture.ServiceResidentAbortPartial
import FormLang.Architecture.ServiceResidentAbortReceived
import FormLang.Architecture.ServiceResidentAbortStop

/-! The controller projection reaches one of three refusal sites. Only
completed transfers belong to xs. A derivation of the full service sweep
is used only after the complete exchange, even if NEXT has not started.
No later batch, stop, ideal link or successful session is a premise. -/
namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}

/-- ECX is reloaded from the live spill across the final empty native probe.
NEXT uses EDI to count retries. Do not move to a fresh Online boundary on
this branch. -/
structure LostNext (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (s : State) (y : XSt) (b : Batch) (out : List Op) : Prop where
  site : Marked false out.length
  endState : ∃ r z n, Controller.TurnRun ram f h s y b r z n ∧
    n ≤ 16960 * b.packets.length ∧ out = (Traffic.send (Publish.nextBytes z)).take out.length ∧
    z.m.mem (z.r RSP + 8) % 2^32 = 0 ∧ Shutdown x z z (z.set 1 (z.m.mem (z.r RSP + 8) % 2^32))

theorem failed_next (p : Online ram x f h input output bs rs es s y k)
    (ok : Batch.Valid h s b)
    (bad : Walk status i (Traffic.advance (play s b).after.count) j false xs) :
    LostNext ram x f h s y b xs := by
  obtain ⟨_,op,tail,eq,_⟩ := bad.failed
  have len : (Traffic.advance (play s b).after.count).length = 12 := by
    simp only [Traffic.advance,Traffic.send,List.length_map,List.length_append,putLE_length]
    decide +kernel
  rw [eq,List.length_append,List.length_cons] at len
  obtain ⟨r,z,n,step,next⟩ := p.extend ok
  have live := step.path.live
  have saved := next.close.saved
  refine ⟨marker false _ (by omega),r,z,n,step,(turn_price step).2,?_,reload step,?_⟩
  · rw [(Publish.markers live.seq).1]
    change xs = (Traffic.advance (play s b).after.count).take xs.length
    rw [eq,List.take_left]
  · rw [reload step]
    exact shutdown_of_post saved (Return.failed live.sp saved.ra) rfl live.terminal.after

/-- Stage of the first unsuccessful poll, with exact cursors on both
sides of every preceding successful stage. -/
inductive Loss (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs) (h : Header)
    (es : List Entry) (s : State) (y : XSt) (k : Nat) (b : Batch)
    (status : Status) (i j : Nat) : List Op → Prop where
  | intake {xs : List Op} : Walk status i (Traffic.intake b) j false xs →
      IntakeSites (Traffic.read resident) →
      Shutdown x y (staged y b xs.length)
        ((staged y b xs.length).set 1 (if xs.length < 2 then 0 else seed h.enabled b.mask)) →
      Loss ram x f h es s y k b status i j xs
  | publication {m l : Nat} {out tail : List Op} {op : Op} {pre post : List Entry} {e : Entry} {v : XSt} :
      Walk status i (Traffic.intake b) m true (Traffic.intake b) →
      Traffic.exchange h.nonce (play s b).entries = out ++ op::tail →
      Walk status m out l true out → Traffic.Poll status l op j false →
      Cause status op.transmit l j → Interrupted ram x f h es s y k b out op pre e post v →
      Loss ram x f h es s y k b status i j (Traffic.intake b ++ out)
  | next {m : Nat} {out : List Op} :
      Walk status i (Traffic.intake b ++ Traffic.exchange h.nonce (play s b).entries) m true
        (Traffic.intake b ++ Traffic.exchange h.nonce (play s b).entries) →
      Walk status m (Traffic.advance (play s b).after.count) j false out →
      LostNext ram x f h s y b out → Loss ram x f h es s y k b status i j
        (Traffic.intake b ++ Traffic.exchange h.nonce (play s b).entries ++ out)

theorem failed_turn (p : Online ram x f h input output bs rs es s y k)
    (ok : Batch.Valid h s b) (bad : Walk status i (Traffic.turn h s b) j false xs) :
    Loss ram x f h es s y k b status i j xs := by
  unfold Traffic.turn at bad
  rcases first bad with early | ⟨_,_,good,stop,rfl⟩
  · rcases first early with start | ⟨_,_,good,stop,rfl⟩
    · exact .intake start intake_sites (received p ok _)
    · obtain ⟨_,_,_,_,_,_,_,eq,moved,fail,err,w⟩ := failed_exchange p ok stop
      exact .publication good eq moved fail err w
  · exact .next good stop (failed_next p ok stop)

#print axioms failed_next
#print axioms failed_turn
end FormLang.Architecture.ServiceResident.Abort
