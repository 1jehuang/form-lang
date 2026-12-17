import FormLang.Stage2.HostedProofOrder
import FormLang.Stage2.ProofNativeGate

/-!
# From the actual proof-service dialogue to six reached guest slots

The service boundary sees commands and whole arena snapshots, never jobs,
parser arguments, checker outputs or a success bit. Match these snapshots
with a verified entry and fetched execution up to RET. The invocation trace
used by the driver theorems is a projection of this evidence. In particular
there is no service obligation for an unreached job or a skipped checker.
-/
namespace FormLang.Stage2.HostedProof
open ProofDriver ProofJobs
open Artifact (Bytes)
open LinuxExec (Entry Steps view returnIP)
open LinuxSeed (address imageBase)

variable {h : RAM} {io : Ports} {j : Job} {e : Event} {es : List Event} {a : Nat}
  {js : List Job} {seed : Bytes} {r : Invocation} {s : St}

def GuestCommand (e : Event) := 10 ≤ e.command ∧ e.command ≤ 15

/-- A nested invocation as seen on the actual service port. Both RAM
observations extend to the last guest word. -/
structure Nested (seed : Bytes) (e : Event) (r : Invocation) : Prop where
  entry : Entry r.window r.initial
  input : Guest e.before (view r.window r.initial).mem
  slot : address seed e.command = some (imageBase + r.start)
  steps : Steps seed r.window.env r.start r.initial returnIP r.final r.count
  output : Guest e.after (view r.window r.final).mem

def Calls (seed : Bytes) (es : List Event) (extra : Nat → Invocation → Prop) : Prop :=
  ∀ e ∈ es, GuestCommand e → ∃ r, Nested seed e r ∧ extra e.command r

abbrev ReturnedCalls (seed : Bytes) (es : List Event) := Calls seed es (fun _ _ => True)

variable {extra : Nat → Invocation → Prop}

theorem Executed.verdict_eq (done : Executed h io s es) : s.mem 12005 = verdict h io := by
  have here := done.status
  rw [verdict,output_flag]
  cases eq : (run h io).fault <;> simp only [ProofDriver.status,eq,SelfHost.Stage1.At_cons] at here ⊢ <;>
    exact here.1

theorem Executed.status_eq (done : Executed h io s es) :
    read s.mem 12005 7 = ProofDriver.status (h 12000) (run h io) := by
  have here := read_eq done.status
  have len : (ProofDriver.status (h 12000) (run h io)).length = 7 := by unfold ProofDriver.status; split <;> rfl
  rwa [len] at here

theorem Ordered.kinds (ord : Ordered h io a js es) (hit : j ∈ js) : 3 ≤ j.kind ∧ j.kind ≤ 5 := by
  have bounds : ∀ k : Job, k.valid (large (h 12012)) = true → 3 ≤ k.kind ∧ k.kind ≤ 5 := by
    intro k ok
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1.1,ok.1.1.2.1⟩
  induction ord with
  | nil => contradiction
  | reject ok | decline ok => cases List.mem_singleton.mp hit; exact bounds _ ok
  | cons ok _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact bounds _ ok
    exact ih rest

/-- Status and address conversion need no premise about the parser
result, the checker result, or the lower caller half of the arena. -/
theorem Nested.transfer {k : Nat} {x y : RAM} (call : Nested seed e r) (obs : Dispatch k x y e) :
    Entry r.window r.initial ∧ Same (view r.window r.initial).mem x ∧
    address seed k = some (imageBase + r.start) ∧
    Steps seed r.window.env r.start r.initial returnIP r.final r.count ∧
    Same y (view r.window r.final).mem := by
  refine ⟨call.entry,fun i hi => (call.input i hi).symm.trans (obs.input i hi),
    obs.command ▸ call.slot,call.steps,?_⟩
  have next : Guest e.after y := obs.after.symm ▸ guest_overlay e.before y
  exact fun i hi => (next i hi).symm.trans (call.output i hi)


/-- Which events were used in a projection, separate from the native
semantics that follow. All occurrences of each reached command satisfy
the service contract, even if two jobs share their entire event. -/
structure Projection (seed : Bytes) (h : RAM) (io : Ports) (es : List Event) (t : Trace)
    (extra : Nat → Invocation → Prop) : Prop where
  parse : ∀ j ∈ (run h io).seen, ∃ e ∈ es, ParseCall h io j e ∧ Nested seed e (t.parse j) ∧ extra (parser j.kind) (t.parse j)
  check : ∀ j, Called h io j → ∃ e ∈ es, CheckCall h io j e ∧ Nested seed e (t.check j) ∧ extra (parser j.kind + 1) (t.check j)

theorem Projection.invoked {t : Trace} (p : Projection seed h io es t extra) : Invoked seed h io t := by
  constructor
  · intro j hit
    obtain ⟨_,_,obs,call,_⟩ := p.parse j hit
    exact call.transfer obs
  · intro j hit
    obtain ⟨_,_,obs,call,_⟩ := p.check j hit
    exact call.transfer obs

/-- Extend a partial relation to a total record. The default is used
only for indices not inspected by any part of the audit. -/
private theorem record (fallback : Invocation) (seen : Job → Prop) (rel : Job → Invocation → Prop)
    (has : ∀ j, seen j → ∃ r, rel j r) : ∃ f : Job → Invocation, ∀ j, seen j → rel j (f j) := by
  classical
  exact ⟨fun j => if hit : seen j then (has j hit).choose else fallback,fun j hit => by
    simpa only [dite_eq_left hit] using (has j hit).choose_spec⟩

theorem Executed.project (done : Executed h io s es) (fallback : Invocation)
    (calls : Calls seed es extra) : ∃ t, Projection seed h io es t extra := by
  have parserCalls : ∀ j ∈ (run h io).seen, ∃ r, ∃ e ∈ es, ParseCall h io j e ∧ Nested seed e r ∧ extra (parser j.kind) r := by
    intro j hit
    obtain ⟨e,mem,obs⟩ := done.ordered.parse hit
    have bounds := done.ordered.kinds hit
    have slot : GuestCommand e := by rw [GuestCommand,obs.command,parser]; omega
    obtain ⟨r,call,more⟩ := calls e mem slot
    exact ⟨r,e,mem,obs,call,obs.command ▸ more⟩
  have checkerCalls : ∀ j, Called h io j → ∃ r, ∃ e ∈ es, CheckCall h io j e ∧ Nested seed e r ∧ extra (parser j.kind + 1) r := by
    intro j hit
    obtain ⟨e,mem,obs⟩ := done.ordered.check hit.1 hit.2
    have bounds := done.ordered.kinds hit.1
    have slot : GuestCommand e := by rw [GuestCommand,obs.command,parser]; omega
    obtain ⟨r,call,more⟩ := calls e mem slot
    exact ⟨r,e,mem,obs,call,obs.command ▸ more⟩
  obtain ⟨p,ps⟩ := record fallback _ _ parserCalls
  obtain ⟨c,cs⟩ := record fallback _ _ checkerCalls
  exact ⟨⟨p,c⟩,ps,cs⟩

/-- Arithmetic on the nested run itself. In slot 10 shifts may wrap by
design. Slots 13 and 15 accept all arithmetic. -/
def clear (seed : Bytes) (cmd : Nat) (r : Invocation) : Bool :=
  if cmd = 10 then TermParserGuest.checkAdds r.count (view r.window r.initial)
  else if cmd = 11 ∨ cmd = 12 ∨ cmd = 14 then r.clear seed else true

def Clean (seed : Bytes) (cmd : Nat) (r : Invocation) := clear seed cmd r = true

abbrev Recorded (seed : Bytes) (es : List Event) := Calls seed es (Clean seed)


theorem Projection.weaken {extra' : Nat → Invocation → Prop} {t : Trace}
    (p : Projection seed h io es t extra) (change : ∀ cmd r, extra cmd r → extra' cmd r) :
    Projection seed h io es t extra' := by
  constructor
  · intro j hit
    obtain ⟨e,mem,req,nest,ok⟩ := p.parse j hit
    exact ⟨e,mem,req,nest,change _ _ ok⟩
  · intro j hit
    obtain ⟨e,mem,req,nest,ok⟩ := p.check j hit
    exact ⟨e,mem,req,nest,change _ _ ok⟩

theorem Projection.monitored {t : Trace} (p : Projection seed h io es t (Clean seed))
    (done : Executed h io s es) : Monitored seed h io t := by
  refine ⟨p.invoked,Trace.clean_iff.mpr ⟨?_,?_⟩⟩
  · intro j hit
    obtain ⟨_,_,_,_,ok⟩ := p.parse j hit
    have bounds := done.ordered.kinds hit
    have kinds : j.kind = 3 ∨ j.kind = 4 ∨ j.kind = 5 := by omega
    rcases kinds with k|k|k <;> simpa [Clean,clear,parser,Invocation.parserOK,k] using ok
  · intro j hit term
    obtain ⟨_,_,_,_,ok⟩ := p.check j hit
    simpa [Clean,clear,parser,term] using ok

theorem Executed.monitored (done : Executed h io s es) (fallback : Invocation)
    (calls : Recorded seed es) : ∃ t, Projection seed h io es t (Clean seed) ∧ Monitored seed h io t := by
  obtain ⟨t,p⟩ := done.project fallback calls
  exact ⟨t,p,p.monitored done⟩

end FormLang.Stage2.HostedProof
