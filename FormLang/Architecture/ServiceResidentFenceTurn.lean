import FormLang.Architecture.ServiceResidentFenceChain
import FormLang.Architecture.ServiceResidentFenceShape
import FormLang.Architecture.ServiceResidentFenceScrub
import FormLang.Architecture.ServiceResidentFenceAdmit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}

/-- At an OUT observe the actual post-store memory. A quiet endpoint is
at entry to the reader; a parked one is at its last defined instruction. -/
def memory : Result → BootByteWalk.Bytes
  | .exit _ s z => Scrub.ram (bytes (machine s)) z.stores
  | dst => bytes (atEnd dst)

def Canonical : Result → Prop
  | .exit ok s z => z = Done.last s ok
  | _ => True

structure Endpoint (x : XSt) (dst : Result) : Prop where
  base : Outside x (atEnd dst)
  finish : Canonical dst

theorem Endpoint.lift (h : Outside x y) (c : Endpoint y dst) : Endpoint x dst :=
  ⟨h.trans c.base, c.finish⟩

theorem Endpoint.actual (p : Endpoint x dst) : Alike (bytes x) (memory dst) := by
  cases dst with
  | exit ok s z =>
    have eq : z = Done.last s ok := p.finish
    subst z
    exact p.base.byte.trans (wiped s)
  | next | quiet | parked => exact p.base.byte

theorem arrival (c : BatchRun ram origin h f i n bank s st d b j t v rows out)
    (arr : Arrive ram origin h p rows out dst) : Endpoint (machine s) dst := by
  have frame := (batch c).1
  cases arr with
  | drained => exact ⟨frame, trivial⟩
  | exhausted => exact ⟨frame, rfl⟩
  | refused => exact ⟨frame, chain_last c.path⟩

theorem turn (c : Turn ram origin h f st d irq p rows k m dst) :
    Endpoint p.cpu dst ∧ ∀ r ∈ rows, Checkpoint p.cpu r := by
  cases c with
  | broken bad => exact ⟨⟨broken bad, break_last bad⟩, by simp⟩
  | quiet write _ => exact ⟨⟨sent write, trivial⟩, by simp⟩
  | parked write miss => exact ⟨⟨(sent write).trans (masked miss.path), trivial⟩, by simp⟩
  | stop write read _ => exact ⟨⟨(sent write).trans (decision read), rfl⟩, by simp⟩
  | declined input bad =>
    obtain ⟨frame, last⟩ := declined bad
    exact ⟨⟨(admitted input).trans frame, last⟩, by simp⟩
  | served input run arr =>
    have start := admitted input
    exact ⟨(arrival run arr).lift start, fun r mem => ((batch run).2 r mem).lift start⟩

#print axioms Endpoint.actual
#print axioms arrival
#print axioms turn

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
