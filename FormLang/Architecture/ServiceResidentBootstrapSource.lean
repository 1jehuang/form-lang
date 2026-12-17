import FormLang.Architecture.ServiceResidentBootstrapToken
import FormLang.Architecture.ServiceResidentBootstrapInvoke
import FormLang.Architecture.ServiceResidentBootstrapPermit
import FormLang.Architecture.ServiceResidentBootstrapWords

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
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
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
/-- The same observed CALL supplies both the controller's live stack and the
bank from which future accounting starts. The overlay is the final exterior
image at this pulse cut, not a fresh image or new packet input. -/
structure Source (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) (q : List Pulse) (v : S) (h : Header) (b : Batch) (s : S)
    (j : Nat) (y : S) : Prop where
  origin : ∃ k t, Submit.Dispatch ram x ie st d irq (List.replicate k .cpu) t h ∧
    s = overlay (Nonce.Shared.traffic x q).1 t ∧ ticks q = k + Submit.price b s.reads j
  valid : h.Valid
  opening : Submit.Opening ram x h b st d s j
  packet : Submit.Loaded ram x h b st d s j y v
  ready : Refill.Loaded ram x h 15 0 (Sys.KResident.bank h.accounts) s st d b j y v
  credit : Credit (machine s) 0

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}

private theorem preserved {rs} (boot : Startup.Run ram cpu plan x)
    (run : Relay.execute x ie st d irq q = some (.active v,rs))
    (p : Submit.Loaded ram x h b st d s j y v) :
    Code s.base.m.mem ∧ Reclaim.Object s.base.m.mem ∧ Renew.Literal s.base.m.mem ∧
      Notify.Marker s.base.m.mem := by
  have lo (a : Nat) (lt : a < 0x101000) : s.base.m.mem a = (machine v).m.mem a :=
    (p.path.path.keep a (by unfold Submit.Away; omega)).symm
  refine ⟨(Packet.attached boot run).keep ?_,(Reclaim.boot boot run).keep lo,
    (Renew.boot boot run).keep lo,(Notify.boot boot run).keep (lo _ (by decide))⟩
  intro a l r
  exact (p.path.path.keep a (by unfold Submit.Away; omega)).symm

theorem source {rs k t} (boot : Startup.Run ram cpu plan x)
    (a : Submit.Dispatch ram x ie st d irq (List.replicate k .cpu) s h)
    (o : Submit.Opening ram x h b st d s j) (load : Submit.Loaded ram x h b st d s j y t)
    (time : ticks q = k + Submit.price b s.reads j)
    (run : Relay.execute x ie st d irq q = some (.active v,rs))
    (eq : v = overlay (Nonce.Shared.traffic x q).1 t) :
    Source ram x ie st d irq q v h b (overlay (Nonce.Shared.traffic x q).1 s) j
      (overlay (Nonce.Shared.traffic x q).1 y) := by
  subst v
  obtain ⟨op,pack⟩ := Relay.probe boot o a.text load q
  obtain ⟨code,obj,lit,mark⟩ := preserved boot run pack
  obtain ⟨ok,en,_⟩ := permit a
  have p := op.ready
  have start : Refill.Start ram x h 15 0 (Sys.KResident.bank h.accounts)
      (overlay (Nonce.Shared.traffic x q).1 s) :=
    ⟨p.ready,p.ring,by decide,p.safe.2,p.saved,p.safe.1,code,a.text.overlay (s := s) _,
      op.pc,op.cx,op.bx,op.data,en,by rw [op.bp]; exact op.valid.nonempty,
      by rw [op.bp]; exact op.valid.maskFits,by rw [op.bp]; exact op.valid.subset,
      op.mask.trans op.bp.symm⟩
  refine ⟨⟨k,s,a,rfl,time⟩,ok,op,pack,invoke start op pack,
    words p ok,obj,lit,mark,?_,Nat.le_of_eq p.zero,by decide⟩
  exact (Nonce.Shared.fill_safe (Nonce.Shared.traffic x q).1 s.base.m.mem 0x109000 (by decide)).trans (inactive boot a)

#print axioms Source
#print axioms source

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
