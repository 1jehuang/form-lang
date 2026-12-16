import FormLang.Architecture.ServiceResidentRelay
import FormLang.Architecture.ServiceResidentGateRounds
import FormLang.Architecture.ServiceResidentGateFirst
import FormLang.Architecture.ServiceResidentGateAccounting

/-! Attach the linked guard to reviewed dispatch, not to bare syntax or a
predicted arrival. The scheduler still uses its explicit primed projection.
Later turns retain their projected intakes, publications and service bodies. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64 Sys.KResident
open ServiceResidentBus
open ServicePilotWirePoll (Status)
open Enroll (machine)

structure Dispatch (ram : BootByteWalk.Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (b : Batch) (bs : List Batch) (t : Stream.Trace)
    (u : State) (n : Review.Book) (p : Enroll.S) (lo hi : Nat) : Prop where
  relay : Relay.Delivery ram x inputs st d j h b bs t u n p lo hi
  guarded : ∀ {ie irq q z rs}, Relay.execute x ie st d irq q = some (z,rs) → Relay.Terminal z →
    ∃ s k y v last cost, Mask.Continued ram x inputs st d j h (b::bs) t u n p lo hi irq s ∧
      Submit.Charge h b p lo hi k ∧ ticks q = Submit.elapsed h b p lo hi k ∧ z = .active v ∧
      Submit.Served ram x inputs h b bs t u n st j y v last cost ∧
      Across ram inputs h (machine y) b bs t.entries u last cost ∧
      ∃ e tail c w m r i src dst out l, (play h.start b).entries = e::tail ∧
        Scheduler.Pick (machine y) w b.mask c ∧ c.owner = e.frame.owner ∧
        c.probes = e.frame.owner+1 ∧ 56 ≤ 40+16*c.probes ∧ 40+16*c.probes ≤ 296 ∧
        Sys.KReady.X64.Native (Submit.translated (machine y) (machine v)) r m
          c.cost (22+16*c.probes) ∧ r.m.mem (r.r RSP) = 0x11e550 ∧
        Accepted (exec1 .ret r) w e.frame.owner ∧
        Controller.Delivery ram inputs h.nonce i src dst (tail.map Entry.frame) w e out l

theorem dispatch {ram cpu plan x inputs st d j h b bs t u n p lo hi}
    (boot : Startup.Run ram cpu plan x) (a : Relay.Delivery ram x inputs st d j h b bs t u n p lo hi) :
    Dispatch ram x inputs st d j h b bs t u n p lo hi := by
  refine ⟨a,?_⟩
  intro ie irq q z rs actual done
  obtain ⟨s,k,y,v,last,cost,cont,price,time,rfl,body⟩ := a.reached actual done
  have text := attached boot actual
  exact ⟨s,k,y,v,last,cost,cont,price,time,rfl,body,across body.picked body.body text,
    first body.picked body.body text⟩

#print axioms Dispatch
#print axioms dispatch
end FormLang.Architecture.ServiceResidentWitnessElf.Gate

namespace FormLang.Architecture.ServiceResident.Grant
open Backend.X64 Sys.KResident Sys.KResident.Review ServiceResidentWitnessElf

def GuardedRun (ram : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {inputs st d j ops h b bs t u n}, Submitted ram x inputs st d j ops .stopped h (b::bs) t u n →
    ∃ p lo hi, Gate.Dispatch ram x inputs st d j h b bs t u n p lo hi

theorem execute_guarded (mem : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run mem cpu plan x ∧ Nonce.Shared.Contract mem x ∧
      Enroll.Fabric.Contract mem x ∧ Done.Bus.Contract mem x ∧
      (∀ f st d limit, 16*limit < 2^64 → ∃ j ops tag,
        Raw.Receipt mem x f st d limit j ops tag ∧ Done.Linked mem x st d j ops tag) ∧
      SubmittedStream mem x ∧ Submit.Contract mem x ∧
      Relay.Contract mem x ∧ ContinuousRun mem x ∧ GuardedRun mem x := by
  obtain ⟨x,boot,bus,header,device,raw,stream,receive,contract,cont⟩ :=
    execute_continuous mem cpu plan
  refine ⟨x,boot,bus,header,device,raw,stream,receive,contract,cont,?_⟩
  intro inputs st d j ops h b bs t u n a
  obtain ⟨p,lo,hi,path⟩ := cont a
  exact ⟨p,lo,hi,Gate.dispatch boot path⟩

#print axioms GuardedRun
#print axioms execute_guarded
end FormLang.Architecture.ServiceResident.Grant
