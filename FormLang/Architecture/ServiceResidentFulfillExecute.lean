import FormLang.Architecture.ServiceResidentFulfillResult
import FormLang.Architecture.ServiceResidentFulfillActive
import FormLang.Architecture.ServiceResidentFulfillBare

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d tail : Status} {irq : Mask.Supply} {q : List Pulse}
variable {g h : Header} {b : Batch} {s y v t : S} {i j k l m n r lo hi : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result} {p a : Port} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange}
variable {tape : Sys.KResident.Stream.Trace} {ops front rest : List Op}

/-- The empty conversation exits directly on the relay clock. Otherwise
start the service at the *observed* CALL, with no changes to register,
device or account state. The controller inputs may be chosen afterwards. -/
def Reached (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) (j : Nat) (h : Header) (old : Book) (visits : List Exchange)
    (w : Sys.KResident.State) (fresh : Book) (tape : Sys.KResident.Stream.Trace)
    (q : List Pulse) (r : Done.State) : List Batch → Prop
  | [] => Done.Bus.output x r = some (0xf4,Scrub.codeFor true) ∧ Done.reads r = j ∧
      Done.cursor r = tape.input.length ∧ Done.Bus.sent r = tape.output ∧ Released x q r
  | b :: bs => ∃ v s k y, r = .active v ∧ Source ram x ie st d irq q v h b s k y ∧
      ∀ f, ∃ rows out xs t z,
        Bootstrap.Run ram x ie st d irq q v h b s k y f rows out xs (.exit true t z) ∧
        Receipt ram x h f st d j old visits w fresh (b::bs) tape (log rows xs) t z

/-- A single, exact relay clock for every initial IF and exterior pulse
list. The post-CALL service uses projected work, not exterior bus ticks. -/
def Delivered (ram : BootByteWalk.Bytes) (x : XSt) (st d : Status) (irq : Mask.Supply)
    (j : Nat) (h : Header) (old : Book) (visits : List Exchange) (w : Sys.KResident.State)
    (fresh : Book) (bs : List Batch) (tape : Sys.KResident.Stream.Trace) : Prop :=
  ∃ k u, ∀ ie, Relay.Limit x ie st d irq k u ∧
    ∀ q, ticks q = k → ∃ r, Relay.execute x ie st d irq q = some (r,(Nonce.Shared.traffic x q).2) ∧
      Relay.Terminal r ∧ Reached ram x ie st d irq j h old visits w fresh tape q r bs

/-- Only used to instantiate the pre-service relay lemma. No fact
about this device is used to constrain the continuation. -/
private def beforeCalls : Controller.Inputs := fun _ =>
  ⟨⟨fun _ => 0,0,0,0,0,0,0,0,fun _ => 0,0,0,0⟩,fun _ => 0,fun _ => .quiet⟩

theorem deliver (boot : Startup.Run ram cpu plan x)
    (vfy : Verified h old visits w fresh bs tape)
    (all : Supply st (offered tape.input tail) irq 0 0 (schedule h bs) j) :
    Delivered ram x st (offered tape.input tail) irq j h old visits w fresh bs tape := by
  cases bs with
  | nil => exact bare boot beforeCalls vfy all
  | cons b bs =>
    obtain ⟨k,v,atTime⟩ := activated boot beforeCalls vfy all
    refine ⟨k,.active v,fun ie => ⟨(atTime ie).1,?_⟩⟩
    intro q time
    obtain ⟨u,actual,term⟩ := (atTime ie).2 q time
    obtain ⟨g,c,s,i,y,src,continueAll⟩ := Bootstrap.continue_at boot actual term
    obtain ⟨same,_,_,_,_,shape,_⟩ := first_batch vfy src
    subst g
    cases shape
    refine ⟨_,actual,term,u,s,i,y,rfl,src,?_⟩
    intro f
    obtain ⟨rows,out,xs,dst,run,fin,_⟩ := continueAll f
    obtain ⟨_,t,z,eq,receipt⟩ := complete boot vfy all run fin
    subst dst
    exact ⟨_,_,_,_,_,run,receipt⟩

#print axioms Reached
#print axioms Delivered
#print axioms deliver

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
