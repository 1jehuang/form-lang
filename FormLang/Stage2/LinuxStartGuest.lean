import FormLang.Stage2.LinuxStartOccurrence
import FormLang.Stage2.ProofBudgetOverrun

/-!
# From Linux entry to the first unaudited parser or checker

The compiler prefix has issued but has not received its slot 21 reply.
Reach the proof driver and its guest on the same nested stack. When a
larger audit exists for a completed command, the cut is inside its own
first excessive guest, not a second possible execution of the compiler.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP view Steps)
open HostPort (Window Deep Event)
open HostedDriver (Build Launch requestState)
open HostedCompile hiding Event
open ProofDriver (Invocation)

variable {j : Build} {w : Window} {prog : Bytes} {x : State}

open ProofGate.Port (FirstCall Overrun)
variable {pre : List Event}

/-- A packet-specific equivalence, not a promise of termination. The
right side uses the actual proof slot input CPU and original translation.
The candidate and earlier compiler events are fixed before choosing n. -/
structure Remeasure (j : Build) (w : Window) (pc : Nat) (x : State) (s u : St) (es : List Event) : Prop where
  necessary : ∀ ⦃n t events tr y⦄, ProofGate.Port.Direct j.seed w n x (sent u) t events tr y →
    ProofDriver.Budget.audit j.seed n (sent u) = true
  candidate : ∃ snap file, ProofGate.Prepared j.plan snap (sent u) (sent u) ∧
    ∀ n, (ProofDriver.Budget.audit j.seed n (sent u) = true ↔
      ∃ out ev, ev.before = sent u ∧ Transaction j.seed n j.input j.world j.root j.files
        j.plan s out es ev snap file) ∧
      (Deep w 131072 → (ProofDriver.Budget.audit j.seed n (sent u) = true ↔
        ∃ t events tr y, ProofGate.Port.Direct j.seed w n x (sent u) t events tr y ∧
          Overrun j.seed w n j.fuel pc x (sent u) events y))

theorem HostCall.remeasure {d : Deep w 256} {site target : Nat} {x y : State} {s u : St}
    (call : HostCall j.seed d 21 (sent u) site x target y)
    (pending : PendingAudit j.seed j.fuel j.input j.world j.root j.files j.plan s u pre)
    (fit : HostPort.Fits s) : Remeasure j d.host target y s u pre := by
  have entry := call.start (sent u)
  have ok := entry.verified
  obtain ⟨_,src,_⟩ := pending.prepared
  obtain ⟨snap,file,prepared,stable⟩ := pending.choose ok fit
  refine ⟨fun _ _ _ _ _ direct => direct.passed ok,
    snap,file,prepared,fun n => ⟨stable n,fun deep => ⟨fun tests => ?_,?_⟩⟩⟩
  · obtain ⟨_,_,_,_,direct⟩ :=
      ProofGate.Port.execute_direct ok src prepared tests entry.stack deep entry.entry entry.mapped
    exact ⟨_,_,_,_,direct,direct.overrun ok prepared.input entry.stack entry.slot pending.cut.2.2⟩
  rintro ⟨_,_,_,_,direct,_⟩
  exact direct.passed ok

/-- Apply `FirstCall.diagnosis` to the guest below with the packet from
`Remeasure.candidate`. No measured run or source plan proof is an input. -/
structure Interrupted (j : Build) (w : Window) (prog : Bytes) (x : State) (r : Invocation) : Prop where
  normalizer : Measurement j r
  physical :
    ∃ y z s u es, Loaded j w prog x y z ∧ Launch j (initial w z) s ∧
      PendingAudit j.seed j.fuel j.input j.world j.root j.files j.plan (requestState s) u es ∧
      ProofDriver.Budget.Incomplete j.seed j.fuel (sent u) ∧
      ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256,
      ∃ pc a ip caller start b n site sender target entered,
        Driver.Start j.seed d z pc a ∧ Steps j.seed d.host.env pc a (ip+31) caller n ∧
        HostCall j.seed e 23 (requestState s).mem ip caller start b ∧
        thread j.seed e.host j.fuel j.input j.world [] start b (site+31) sender es ∧
        Reads j e.host start b (site+31) sender es ∧
        Occurrence j.seed e.host j.fuel j.input j.world start b (site+31) sender es j.root j.files
          j.plan (requestState s) r true ∧
        HostCall j.seed f 21 (sent u) site sender target entered ∧
        (es.map Event.command).count 16 = 1 ∧ (es.map Event.command).count 21 = 0 ∧
        Remeasure j f.host target entered (requestState s) u es ∧
        ∃ i guest staged addr cpu,
          FirstCall j.seed f.host j.fuel entered (sent u) target i guest staged addr cpu

theorem Incomplete.measured (gap : Incomplete j w prog x) : ∃ r, Measurement j r := by
  obtain ⟨_,_,_,_,_,_,_,pending,_,physical⟩ := gap.cut
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,start,_⟩ := physical.chain
  obtain ⟨_,⟨res,plan⟩,_⟩ := pending.prepared
  apply Normalize.total start.verified
  rw [plan.parsed.exact]; exact res

theorem Incomplete.interrupted (gap : Incomplete j w prog x) : ∃ r, Interrupted j w prog x r := by
  obtain ⟨r,m⟩ := gap.measured
  obtain ⟨y,z,s,u,es,load,launch,pending,bad,d,e,f,pc,a,ip,c,start,b,n,site,sender,target,entered,
    init,steps,compile,inner,reads,normal,call,once,none,first⟩ := gap.occurrence m
  exact ⟨r,m,y,z,s,u,es,load,launch,pending,bad,d,e,f,pc,a,ip,c,start,b,n,site,sender,target,entered,
    init,steps,compile,inner,reads,normal,call,once,none,call.remeasure pending launch.fit,first⟩

end FormLang.Stage2.LinuxStart
