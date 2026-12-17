import FormLang.Architecture.ServiceResidentFenceEvents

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
open Hardware.ServiceDma (Reply Request run)

/-- At one observed cut, append any finite burst of checked reads or
writes. Memory outside the reservation and all replies are exactly the
ones obtained by omitting the CPU work. Inside the reservation even the
last byte equals its value *at the cut*. No CPU resume law is presumed. -/
structure Probes (ram : BootByteWalk.Bytes) (q : List Pulse) (rs : List Reply)
    (m : BootByteWalk.Bytes) : Prop where
  exterior : Alike (baseline ram q).1 m
  replies : rs = (baseline ram q).2
  test : ∀ zs : List (Request reserved),
    Alike (run (requests q ++ zs) ram).1 (run zs m).1 ∧
    rs ++ (run zs m).2 = (run (requests q ++ zs) ram).2 ∧
    ∀ p, reserved p → (run zs m).1 p = m p

variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}
variable {rs : List Reply} {mem other : BootByteWalk.Bytes}

theorem probe (seen : Alike (baseline ram q).1 mem) (replies : rs = (baseline ram q).2) :
    Probes ram q rs mem := by
  subst rs
  exact ⟨seen, rfl, continued seen⟩

theorem Probes.also (a : Probes ram q rs mem) (b : Alike mem other) :
    Probes ram q rs other := probe (a.exterior.trans b) a.replies

theorem Probes.compare {ram' q' rs'} (a : Probes ram q rs mem)
    (b : Probes ram' q' rs' other) (same : Alike ram ram') (events : requests q = requests q')
    (zs : List (Request reserved)) : rs = rs' ∧ (run zs mem).2 = (run zs other).2 ∧
    Alike (run zs mem).1 (run zs other).1 := by
  have seed := same.traffic (requests q)
  have eq : rs = rs' := by
    rw [a.replies, b.replies, baseline, baseline, ← events]
    exact seed.2.1.symm
  have common : Alike (baseline ram q).1 (baseline ram' q').1 := by
    rw [baseline, baseline, ← events]
    exact seed.1
  obtain ⟨outside, replies, _⟩ := (a.exterior.same (common.trans b.exterior)).traffic zs
  exact ⟨eq, replies.symm, outside⟩

theorem observed {u} (boot : Startup.Run ram cpu plan origin)
    (actual : Relay.execute origin ie st d irq q = some (u,rs)) :
    Probes ram q rs (Done.Bus.memory u) :=
  probe (initial boot actual).1 (initial boot actual).2

#print axioms probe
#print axioms Probes.also
#print axioms Probes.compare
#print axioms observed

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
