import FormLang.Architecture.ServicePilotCutPair
import FormLang.Architecture.ServicePilotFullDebit

/-! Connect the arithmetic at the host test's byte indices to actual
interrupted histories. The maximum-size packets are the logical fixture,
not a verification of serial_faults.c or of physical status schedules. -/
namespace FormLang.Architecture.ServicePilotCutRegression
open Backend.X64 (XSt)
open ServicePilotHistory (Schedule)
open ServicePilotWireWindow (Bytes Dialog peer)
open ServicePilotWirePoll (Status cutStatus ops hello)
open ServicePilotSession (exchange plan)
open ServicePilotMailExamples (maximum)
open ServicePilotWireStop (Cut)
open ServicePilotFinalScan (Output)
open ServicePilotInterrupted (Interrupted)
open ServicePilotFullDebit (Balances)

/-- At byte i the two histories share the retained mailbox, all three
machine endpoints and both guest costs. Only their line statuses and
terminal observations need differ. Nat subtraction saturates during MAIL. -/
def At (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (suffix : Bytes) (i : Nat) : Prop :=
  let bs := peer 6 maximum ++ suffix
  ∃ d pre c w mid y k l o t,
    pre.length = i ∧
    Interrupted ram x f (cutStatus i 0x23) bs maximum d c w mid y k l o ∧
    Interrupted ram x f (cutStatus i 0) bs maximum d c w mid y k l t ∧
    ServicePilotCutPair.Observed d pre y o t ∧
    c.paid.length = (i-5+4)/274 ∧ c.released.length = (i-5)/274 ∧
    Balances c y ((i-5+4)/274)

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {bs : Bytes} {d : Dialog} {c : Cut} {k l : Nat} {o : Output}

/-- These balances hold for every compatible status stream, not only for
immediate errors or the two extreme readiness schedules in At. -/
theorem offsets (h : Interrupted ram x f s bs maximum d c w mid y k l o) :
    let i := (exchange s d).moved.length
    i < 1649 ∧ c.paid.length = (i-5+4)/274 ∧ c.released.length = (i-5)/274 ∧
      Balances c y ((i-5+4)/274) := by
  obtain ⟨_,_,_,_,_,_,hp,loc,_⟩ := h.first
  obtain ⟨lt,paid,released⟩ := ServicePilotFullOffsets.offsets loc
  exact ⟨lt,paid,released,ServicePilotFullDebit.offsets loc hp h.account h.machine⟩

/-- No enumeration of error locations or guest execution by reduction.
Each permitted index has both witnesses and none exists at exhaustion. -/
theorem all_cuts (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (suffix : Bytes) (i : Nat) :
    At ram x f suffix i ↔ i < 1649 := by
  constructor
  · rintro ⟨d,pre,c,w,mid,y,k,l,o,t,rfl,h,_,obs,_⟩
    have lt := (offsets h).1
    rw [obs.errorMoved] at lt
    exact lt
  · intro lt
    obtain ⟨d,_,_,_,_,_,_,ref,_⟩ := ServicePilotSession.execute ram x f
      (ServicePilotWirePoll.immediate 999999) (ps := maximum) rfl suffix
    obtain ⟨pre,bad,rest,eq,rfl⟩ := (ServicePilotFullOffsets.indices ref.machine.protocol.window i).mpr lt
    have split : plan d = pre ++ bad :: rest :=
      (congrArg (fun log => ops (hello :: log)) ref.wire.2.2.2).trans eq.symm
    obtain ⟨c,w,mid,y,k,l,o,t,h,r,obs⟩ := ServicePilotCutPair.realize ram x f ref.wire split
    have result := (offsets h).2
    rw [obs.errorMoved] at result
    exact ⟨d,pre,c,w,mid,y,k,l,o,t,rfl,h,r,obs,result⟩

#print axioms offsets
#print axioms all_cuts

end FormLang.Architecture.ServicePilotCutRegression
