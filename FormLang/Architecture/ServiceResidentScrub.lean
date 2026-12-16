import FormLang.Architecture.ServiceResidentCharge
import FormLang.Architecture.ServiceResidentScrubChain
import FormLang.Architecture.ServiceResidentScrubFinish
import FormLang.Architecture.ServiceResidentScrubTimer

/-! Resident cleanup from one loaded boot. The status and data streams need
not be well-formed. A live or waiting cut is not a shutdown. An expired tick
is an alternative to completing a paid call, not a subsequent event. -/
namespace FormLang.Architecture.ServiceResident.Cleanup
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServicePilotLiveDecode (bytes)
open ServiceResidentWipe.Scrub (Text Mapped Site)

open ServiceResidentWitnessElf.Traffic (Op)
open ServicePilotWirePoll (Status)
open Charge (ledger)

/-- The endpoint producing the bank readback is also the start of cleanup
when the controller returns. A malformed or interrupted header needs no bank. -/
def ConfirmedFor (post : Post) (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (j : Nat) (xs : List Op) (tag : Raw.Tag) : Prop :=
  let rx := Traffic.stream false xs
  (tag = .rejected ∧ Raw.Head x status j xs ∧ ledger rx = [] ∧
    ∃ w, Abort.Rejected x w ∧ post w 0x1003da false 20523) ∨
  ∃ h tail v w, readHeader rx = some (h,tail) ∧ Charge.At mem x f h (ledger rx) v ∧
    Charge.Endpoint mem x status j xs v w tag ∧ Charge.Readback h (ledger rx) w ∧
    FinishFor post mem w tag ∧ ∀ e ∈ ledger rx, TimedFor post mem f h.nonce e

def Confirmed (mem : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (j : Nat) (xs : List Op) (tag : Raw.Tag) : Prop :=
  ConfirmedFor Mapped mem x f status j xs tag

/-- Strengthen all terminal paths without obtaining a second boot, readback,
controller history, or paid call. -/
theorem Confirmed.lift {mem x f status j xs tag} (h : Confirmed mem x f status j xs tag)
    {post : Post} (push : ∀ {w pc c k}, Mapped w pc c k → post w pc c k) :
    ConfirmedFor post mem x f status j xs tag := by
  rcases h with ⟨bad,head,nil,w,rej,m⟩ | ⟨a,tail,v,w,header,path,last,bank,done,ticks⟩
  · exact .inl ⟨bad,head,nil,w,rej,push m⟩
  · exact .inr ⟨a,tail,v,w,header,path,last,bank,Finish.lift done push,
      fun e he => Timed.lift (ticks e he) push⟩

theorem confirm {mem initialCPU plan x f status j xs tag}
    (boot : Startup.Run mem initialCPU plan x) (paid : Charge.Statement mem x f status j xs tag) :
    Confirmed mem x f status j xs tag := by
  have start := initial boot
  rcases paid with ⟨tag,head,nil,_⟩ | ⟨h,tail,v,w,header,path,endpoint,read⟩
  · exact Or.inl ⟨tag,head,nil,early head start⟩
  · have keep := origin path start
    refine Or.inr ⟨h,tail,v,w,header,path,endpoint,read,finish endpoint keep.text,?_⟩
    intro e he
    obtain ⟨_,_,_,_,_,_,call,text⟩ := keep.issued e he
    exact timed call text

theorem execute (mem : BootByteWalk.Bytes) (initialCPU : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem initialCPU plan x ∧ Raw.Guards (Traffic.read resident) ∧
      ∀ f status d (limit : Nat), 16*limit < 2^64 →
        ∃ j xs tag, Raw.Receipt mem x f status d limit j xs tag ∧ Raw.Samples status limit j xs tag ∧
          Confirmed mem x f status j xs tag ∧
          ∀ {other y g k ys q}, Raw.Receipt other y g status d limit k ys q →
            j = k ∧ xs = ys ∧ tag = q := by
  obtain ⟨x,boot,sites,run⟩ := Charge.execute mem initialCPU plan
  refine ⟨x,boot,sites,?_⟩
  intro f status d limit fits
  obtain ⟨j,xs,tag,r,bound,paid,unique⟩ := run f status d limit fits
  exact ⟨j,xs,tag,r,bound,confirm boot paid,unique⟩

#print axioms Confirmed.lift
#print axioms confirm
#print axioms execute
end FormLang.Architecture.ServiceResident.Cleanup
