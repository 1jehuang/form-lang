import FormLang.Architecture.ServiceResidentInterruptTrack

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
variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v v' : St}
  {c next z o out g x y t w x' : XSt} {dev : Device} {b n m k pc p i j budget : Nat}
  {tick d : Tick} {r : Pattern n}
variable {cl : SafeCall ram s c q next b u z o n} {a h l e : Mark} {ts ls rs : List (Nat × Tick)}

/-- After the final timer return the next guest instruction must be RET.
In particular the restore is not reconstructed from the reference. -/
def finish (r : Pattern n) (v : St) (w : XSt) : Mark :=
  ⟨v,0x2001a1,w,n,3-r.count⟩

private theorem initial (one : One cl tick i pc y x v) :
    Line (start s c q u) ⟨u,pc,y,i,3⟩ ∧
    Change cl ⟨u,pc,y,i,3⟩ tick ⟨v,pc,x,i,2⟩ :=
  ⟨⟨Nat.zero_le _,one.ref,rfl,rfl⟩,
    rfl,rfl,rfl,Nat.succ_pos _,one.switched,_,one.point⟩

private theorem again {one : One cl tick i pc y x v}
    (two : Two one d j p t w x' v') :
    Line ⟨v,pc,x,i,2⟩ ⟨v,p,w,i+j,2⟩ ∧
    Change cl ⟨v,p,w,i+j,2⟩ d ⟨v',p,x',i+j,1⟩ := by
  refine ⟨⟨Nat.le_add_right i j,?_,rfl,rfl⟩,
    rfl,rfl,rfl,Nat.succ_pos _,two.switched,_,two.point⟩
  change Live pc x p w (i+j-i)
  rw [Nat.add_sub_cancel_left]
  exact two.path

/-- Unroll the *recorded* gap witnesses. No calls to the scheduling
existence proofs and no new choices of the endpoint or timer inputs. -/
theorem follow (path : Path cl r v w) :
    Track cl (start s c q u) (events r) (finish r v w) := by
  cases r with
  | quiet =>
    obtain ⟨rfl,rfl⟩ := path
    exact .done ⟨Nat.zero_le _,cl.decoded.run.invoke,rfl,rfl⟩
  | once a i fit =>
    obtain ⟨_,_,_,one,tail,_⟩ := path
    exact .tick (initial one).1 (initial one).2 (.done ⟨fit,tail,rfl,rfl⟩)
  | twice a d i j fit =>
    obtain ⟨_,_,_,_,one,_,_,_,_,two,tail,_⟩ := path
    exact .tick (initial one).1 (initial one).2
      (.tick (again two).1 (again two).2 (.done ⟨fit,tail,rfl,rfl⟩))

#print axioms follow

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
