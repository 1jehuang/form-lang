import FormLang.Architecture.ServiceResidentChargeLoss
import FormLang.Architecture.ServiceResidentChargeStartup
import FormLang.Architecture.ServiceResidentChargePrefix

/-! The last accounted service state, the bank just before the terminal wipe
(if any), and the observed RX are linked. Failure before completing READY
has no guest decisions, even when the entire valid header has arrived. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

open ResidentPoll (Cursor)

variable {limit : Nat} {tag : Raw.Tag} {w : XSt}

/-- Keep the reason and the actual return projection, not just an abstract
success flag. Reaching the horizon is not a shutdown. -/
def Endpoint (ram : BootByteWalk.Bytes) (x : XSt) (status : Status) (j : Nat) (xs : List Op)
    (v w : XSt) : Raw.Tag → Prop
  | .online | .waiting => w = v ∧ Vacant ram v
  | .rejected => ∃ z u, Same v z ∧ Abort.Shutdown x v z u ∧ w = Return.afterRet u
  | .stopped => Shutdown x v xs status j ∧
      w = Return.afterRet (returnState v (status (j-1)))

theorem Endpoint.bank (endAt : Endpoint ram x status j xs v w tag) : Same v w := by
  cases tag with
  | online | waiting => rw [endAt.1]; exact Same.refl _
  | rejected =>
    obtain ⟨_,_,same,ret,rfl⟩ := endAt
    exact same.ret ret.ret
  | stopped =>
    rw [endAt.2]
    have same : Same v (Return.sample v (status (j-1))) := ⟨fun _ _ _ => rfl,rfl⟩
    exact same.ret endAt.1.ret

/-- Replaying RX identifies the header and every issued decision, not
which replies were delivered. A failure before READY has no such bank. -/
def Accounted (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (status : Status) (j : Nat) (xs : List Op) (tag : Raw.Tag) : Prop :=
  let rx := Traffic.stream false xs
  (tag = .rejected ∧ Raw.Head x status j xs ∧ ledger rx = [] ∧ ∃ w, Abort.Rejected x w) ∨
  ∃ h tail v w, readHeader rx = some (h,tail) ∧ At ram x f h (ledger rx) v ∧
    Endpoint ram x status j xs v w tag

private theorem boundary (c : Cursor ram x f h status bs es s y k i front) :
    ∃ tail, readHeader (Traffic.stream false front) = some (h,tail) ∧
      At ram x f h (ledger (Traffic.stream false front)) y := by
  obtain ⟨_,_,_,p,_⟩ := c.online
  obtain ⟨tail,dec⟩ := header c []
  have eq := append c []
  rw [List.append_nil,empty (show readBatch h s [] = none from rfl),List.append_nil] at eq
  rw [List.append_nil] at dec
  rw [eq]
  exact ⟨_,dec,.boundary p⟩

theorem account (r : Raw.Receipt ram x f status d limit j xs tag) :
    Accounted ram x f status j xs tag := by
  cases r.result with
  | opening head =>
    refine Or.inl ⟨rfl,head,?_,?_⟩
    · unfold ledger
      rcases opening head with dec | ⟨_,dec⟩ <;> rw [dec] <;> rfl
    · cases head with
      | malformed _ _ _ _ _ ret => exact ⟨_,ret⟩
      | interrupted _ _ bad => exact ⟨_,bad.result⟩
  | online _ c _ | waiting _ c _ _ =>
    obtain ⟨_,dec,path⟩ := boundary c
    exact Or.inr ⟨_,_,_,_,dec,path,rfl,c.clean⟩
  | failed _ c _ bad =>
    obtain ⟨_,_,_,p,_⟩ := c.online
    obtain ⟨_,_,_,path,same,ret⟩ := refused p bad
    refine Or.inr ?_
    rw [Traffic.stream_append, append c]
    obtain ⟨_,dec⟩ := header c (Traffic.stream false _)
    exact ⟨_,_,_,_,dec,path,_,_,same,ret,rfl⟩
  | stopped _ done =>
    obtain ⟨_,_,_,s,_,_,_,_,_,c,eq,m,_,_,shut,_⟩ := done.endState
    obtain ⟨_,_,_,p,_⟩ := c.online
    obtain ⟨_,dec⟩ := header c (Traffic.stream false (Abort.drain s))
    refine Or.inr ?_
    rw [eq,Traffic.stream_append,append c,empty (drain _ m.run),List.append_nil]
    rw [eq] at shut
    exact ⟨_,_,_,_,dec,.boundary p,shut,rfl⟩

#print axioms Endpoint.bank
#print axioms account
end FormLang.Architecture.ServiceResident.Charge
