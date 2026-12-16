import FormLang.Architecture.ServiceResidentPacketFirst
import FormLang.Architecture.ServiceResidentPacketAfter
import FormLang.Architecture.ServiceResidentPacketExact
import FormLang.Architecture.ServiceResidentPacketCut

/-! The PC-driven parser continues at the flag store on the very machine
used for admission. This refines the guard and parser, not all later C code.
The predicate is conditional on actual first dispatch of a reviewed stream. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64 Sys.KResident
open ServiceResidentBus
open ServicePilotWirePoll (Status)
open Enroll (machine)

theorem Checked.after {x y e ram f nonce n s t fs v k} (a : Checked x y e)
    (d : Controller.Delivery ram f nonce n s t fs x e v k) :
    Controller.Live ram nonce n s (e.frame::fs) y ∧
    Admission.choose y e.frame.owner = Admission.choose x e.frame.owner ∧
    (e.frame.decode = none → t = s ∧ e.post = s e.frame.owner) := by
  have fr : Frame x y := a.result.path.frame
  exact ⟨fr.live d.before,fr.choose _,fun bad => (rejected d bad).2.2.2⟩

structure Dispatch (ram : BootByteWalk.Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (b : Batch) (bs : List Batch) (t : Stream.Trace)
    (u : State) (n : Review.Book) (p : Enroll.S) (lo hi : Nat) : Prop where
  gate : Gate.Dispatch ram x inputs st d j h b bs t u n p lo hi
  checked : ∀ {ie irq q z rs}, Relay.execute x ie st d irq q = some (z,rs) → Relay.Terminal z →
    ∃ s k y v last cost, Mask.Continued ram x inputs st d j h (b::bs) t u n p lo hi irq s ∧
      Submit.Charge h b p lo hi k ∧ ServiceResidentBus.ticks q = Submit.elapsed h b p lo hi k ∧ z = .active v ∧
      Submit.Served ram x inputs h b bs t u n st j y v last cost ∧
      Gate.Across ram inputs h (machine y) b bs t.entries u last cost ∧
      First ram inputs h b y v ∧ History ram inputs h (b::bs) t.entries u last

theorem dispatch {ram cpu plan x inputs st d j h b bs t u n p lo hi}
    (boot : Startup.Run ram cpu plan x) (a : Gate.Dispatch ram x inputs st d j h b bs t u n p lo hi) :
    Dispatch ram x inputs st d j h b bs t u n p lo hi := by
  refine ⟨a,?_⟩
  intro ie irq q z rs actual done
  obtain ⟨s,k,y,v,last,cost,cont,price,time,rfl,body,g,head⟩ := a.guarded actual done
  have code := restore body.picked body.body (attached boot actual)
  exact ⟨s,k,y,v,last,cost,cont,price,time,rfl,body,g,first code head,history g code⟩

#print axioms Checked.after
#print axioms Dispatch
#print axioms dispatch
end FormLang.Architecture.ServiceResidentWitnessElf.Packet

namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf

def PacketRun (ram : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {inputs st d j ops h b bs t u n}, Submitted ram x inputs st d j ops .stopped h (b::bs) t u n →
    ∃ p lo hi, Packet.Dispatch ram x inputs st d j h b bs t u n p lo hi

theorem execute_packets (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ Done.Bus.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Done.Linked mem x st d j ops tag) ∧
      SubmittedStream mem x ∧ Submit.Contract mem x ∧
      Relay.Contract mem x ∧ ContinuousRun mem x ∧ GuardedRun mem x ∧ PacketRun mem x := by
  obtain ⟨x,boot,bus,header,device,raw,stream,receive,contract,cont,guards⟩ :=
    execute_guarded mem cpu plan
  refine ⟨x,boot,bus,header,device,raw,stream,receive,contract,cont,guards,?_⟩
  intro inputs st d j ops h b bs t u n a
  obtain ⟨p,lo,hi,path⟩ := guards a
  exact ⟨p,lo,hi,Packet.dispatch boot path⟩

#print axioms PacketRun
#print axioms execute_packets
end FormLang.Architecture.ServiceResident.Grant
