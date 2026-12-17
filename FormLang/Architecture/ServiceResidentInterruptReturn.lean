import FormLang.Architecture.ServiceResidentInterruptVisit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode renaming Trace → Live
open ServicePilotInvokeSafety (SafeCall entryState attempt Checked Private)
open ServicePilotTickReplay (Segment Match)
open ServicePilotTickSync (Sync)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickPrefix (One Two)
open ServicePilotNormal (guest)
open ServiceResidentWipe
open ServiceResidentDma (reserved)
open Preemption (Device Invocation Template Path Reference)
open Fence (Outside Alike Probes)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotLiveDecode (Text bytes)
open ServicePilotGuestDecode (leave decodeInt)
open ServicePilotCallWarm (prime)
open ServicePilotLoadedText (decodeAt ingress)
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n}

private theorem pathRet (path : Path cl r v w) :
    decodeAt (bytes w) 0x2001a1 = some (.ret,1) ∧
    Guest.RetAccess.destination w = some 0x200005 ∧
    decodeInt (ingress (bytes (leave w))) (Guest.RetAccess.destination w) = some (129,0x200007) := by
  have resumed {k} (sync : Sync k z w) := ServicePilotTickRet.run cl.execution.run
    sync.agrees sync.ready sync.valid sync.key
    (sync.text (cl.decoded.run.every_prefix cl.decoded.run.invoke).text) sync.privateEq
  cases r with
  | quiet =>
    obtain ⟨_,rfl⟩ := path
    exact ⟨cl.decoded.run.ret,cl.decoded.run.target,cl.decoded.run.int⟩
  | once a i fit =>
    obtain ⟨_,_,_,_,_,sync⟩ := path
    have e := resumed sync
    exact ⟨e.ret,e.target,e.decoded⟩
  | twice a d i j fit =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sync⟩ := path
    have e := resumed sync
    exact ⟨e.ret,e.target,e.decoded⟩

/-- The live RET selects INT 129 and ends the straight-line guest drive. -/
theorem Visit.ret (job : Visit ram dev q c out n u z next o v w) :
    decodeAt (bytes w) 0x2001a1 = some (.ret,1) ∧
    Guest.RetAccess.destination w = some 0x200005 ∧
    decodeInt (ingress (bytes (leave w))) (Guest.RetAccess.destination w) = some (129,0x200007) ∧
    drive 1 0x2001a1 w = none := by
  obtain ⟨ret,target,int⟩ := pathRet job.recorded
  refine ⟨ret,target,int,?_⟩
  rw [drive,ret]
  rfl

#print axioms Visit.ret

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
