import FormLang.Architecture.ServiceResidentChargeReceipt
import FormLang.Architecture.ServiceResidentScrubLinked

/-! Link the actual return state to cleanup. A live polling cut has not returned. -/
namespace FormLang.Architecture.ServiceResident.Cleanup
open Backend.X64 ServiceResidentWitnessElf ServiceResidentWipe.Scrub
open ServicePilotLiveDecode (bytes)

/-- A postcondition on a mapped terminal entry. Waiting or continuing a
session does not establish any terminal postcondition. -/
abbrev Post := XSt → Nat → Bool → Nat → Prop

def FinishFor (post : Post) (mem : BootByteWalk.Bytes) (w : XSt) : Raw.Tag → Prop
  | .online | .waiting => Vacant mem w
  | .stopped => post w 0x1003da true 20524
  | .rejected => post w 0x1003da false 20523

def Finish (mem : BootByteWalk.Bytes) (w : XSt) : Raw.Tag → Prop := FinishFor Mapped mem w

theorem Finish.lift {mem w tag} (h : Finish mem w tag) {post : Post}
    (push : ∀ {x pc c k}, Mapped x pc c k → post x pc c k) : FinishFor post mem w tag := by
  cases tag with
  | online | waiting => exact h
  | stopped | rejected => exact push h

private theorem refused {x w : XSt} (r : Abort.Rejected x w) (txt : Text (bytes w)) :
    Mapped w 0x1003da false 20523 :=
  ⟨ret_link (clean := false) txt r.eax, (same_pages Return.wipeCode).mp r.ready⟩

theorem finish {mem x status j xs v w tag} (p : Charge.Endpoint mem x status j xs v w tag)
    (txt : Text (bytes v)) : Finish mem w tag := by
  cases tag with
  | online | waiting => rw [p.1]; exact p.2
  | rejected =>
    obtain ⟨_, _, _, shut, rfl⟩ := p
    exact refused shut.rejected (txt.of_wiped Return.wipeCode shut.same)
  | stopped =>
    rw [p.2]
    refine ⟨ret_link (clean := true) ?_ p.1.ret.eax, (same_pages Return.wipeCode).mp p.1.ready⟩
    rw [p.1.ret.same]
    exact txt

theorem early {x status j xs} (head : Raw.Head x status j xs) (txt : Text (bytes x)) :
    ∃ w, Abort.Rejected x w ∧ Mapped w 0x1003da false 20523 := by
  cases head with
  | malformed _ _ _ _ frame r =>
    exact ⟨_, r, refused r (txt.of_wiped Return.wipeCode frame.same)⟩
  | interrupted _ _ bad =>
    exact ⟨_, bad.result, refused bad.result (txt.of_wiped Return.wipeCode bad.frame.same)⟩

#print axioms Finish.lift
#print axioms finish
#print axioms early
end FormLang.Architecture.ServiceResident.Cleanup
