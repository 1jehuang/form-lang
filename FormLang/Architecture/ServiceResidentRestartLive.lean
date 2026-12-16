import FormLang.Architecture.ServiceResidentRestartIssued
import FormLang.Architecture.ServiceResidentFabric

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

open Backend.X64 ServiceResidentWitnessElf
open ServicePilotWirePoll (Status)

/-- One independently initialized projected guest per visit. The horizon
is the existing finite-turn cap. No relationship across machines, schedules
or input tails, and no fairness assumption on status samples. -/
structure Conditions where
  mem : BootByteWalk.Bytes
  cpu : XSt
  plan : ServicePilotProbeBoot.Plan
  inputs : Controller.Inputs
  status : Status
  tail : Nat → UInt8
  limit : Nat
  fits : 16 * limit < 2^64

/-- Each visit keeps its own linked header trace and, on STOP, the actual
post-header machine used for all charged slices, pre-wipe rows and RET.
Each checked device history reaches the same header clock or refusal. -/
def Visit.Played (b : Visit) (w : Conditions) (rx : Bytes) : Prop :=
  ∃ x h m u n bs t j ops tag, Startup.Run w.mem w.cpu w.plan x ∧
    Nonce.Shared.Contract w.mem x ∧ Enroll.Fabric.Contract w.mem x ∧
    start? b.header b.initial = some (h,m) ∧
    Approved h h.start m b.turns u n ∧ Verified h m b.turns u n bs t ∧
    Raw.Receipt w.mem x w.inputs w.status (offered t.input w.tail) w.limit j ops tag ∧
    Raw.Samples w.status w.limit j ops tag ∧
    Observed w.mem x w.inputs w.status j ops tag h bs t m n ∧
    Scheduled w.mem x w.inputs w.status (offered t.input w.tail) j ops tag h bs t u n ∧
    (w.status = (fun _ => 0x21) → b.turns.length < w.limit →
      j = t.input.length + t.output.length ∧ ops = Traffic.schedule h bs ∧ tag = .stopped) ∧
    rx = Traffic.stream false ops

theorem Visit.play {b : Visit} {a z} (ok : b.run a = some z) (w : Conditions) :
    ∃ rx, b.Played w rx := by
  obtain ⟨h,m,u,n,start,_,approved,_⟩ := Visit.run_iff.mp ok
  obtain ⟨x,boot,bus,fabric,stream⟩ := execute_fabric w.mem w.cpu w.plan
  obtain ⟨bs,t,v,run⟩ := stream start approved
  obtain ⟨j,ops,tag,r,samples,obs,paid,done⟩ := run w.inputs w.status w.tail w.limit w.fits
  exact ⟨_,x,h,m,u,n,bs,t,j,ops,tag,boot,bus,fabric,start,approved,v,r,samples,obs,paid,done,rfl⟩

theorem Visit.Played.received {b : Visit} {w rx} (r : b.Played w rx) : b.received rx := by
  obtain ⟨_,_,_,_,_,_,t,_,_,_,_,_,_,start,_,v,_,_,obs,_,_,rfl⟩ := r
  obtain ⟨rest,eq⟩ := obs.rx
  exact ⟨t,rest,by rw [(start_iff.mp start).2.1, v.forecast],eq⟩

/-- Charge only the chosen slot of each guest in order. Recovery without
submission does not run a guest or consume a machine index. -/
inductive Sessions (env : Nat → Conditions) : Nat → List Part → List Entry → Prop where
  | nil (i) : Sessions env i [] []
  | boot {i ps es rx} {b : Visit} (run : b.Played (env i) rx) (tail : Sessions env (i+1) ps es) :
      Sessions env i (.boot b :: ps) (owned b.slot (Charge.ledger rx) ++ es)
  | gap {i ps es} (g : Lost) (tail : Sessions env i ps es) : Sessions env i (.gap g :: ps) es

theorem sessions {p a ps z} (ok : replay p a ps = some z) (env : Nat → Conditions) (i : Nat) :
    ∃ es, Sessions env i ps es := by
  induction ps generalizing a i with
  | nil => exact ⟨[],.nil _⟩
  | cons part ps ih =>
    obtain ⟨b,head,rest⟩ := (split (xs := [part]) (ys := ps)).mp ok
    simp [replay,List.foldlM_cons] at head
    cases part with
    | boot v =>
      obtain ⟨rx,shot⟩ := Visit.play (b := v) head (env i)
      obtain ⟨es,tail⟩ := ih rest (i+1)
      exact ⟨_,.boot shot tail⟩
    | gap g =>
      obtain ⟨es,tail⟩ := ih rest i
      exact ⟨_,.gap g tail⟩

theorem Sessions.charged {env i ps es} (s : Sessions env i ps es) : Charged ps es := by
  induction s with
  | nil => exact .nil
  | boot run _ ih => exact .boot run.received ih
  | gap g _ ih => exact .gap g ih

#print axioms Visit.play
#print axioms Visit.Played.received
#print axioms sessions
#print axioms Sessions.charged

end FormLang.Architecture.ServiceResident.Grant.Restart
