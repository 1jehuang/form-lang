import FormLang.Architecture.ServiceResidentFenceWork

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

/-- Every reset cut agrees with the restored service result outside reserved RAM. -/
theorem reset_at {dev req endAt result steps}
    (g : Resume.Jump ram dev x e a req endAt result steps) (k : Nat) (le : k ≤ 4126) :
    ∃ u, Reclaim.drive k ⟨0x11e713,ServiceResidentReset.prime endAt⟩ = some u ∧
      Outside a.result u.cpu := by
  obtain ⟨_, _, u, _, drive, frame, _⟩ := g.reset_at ⟨0, 0, []⟩ k le
  refine ⟨u, drive, ?_⟩
  rw [g.restored]
  intro p off
  unfold reserved at off
  have post := g.complete.post
  have away : ¬ ServiceResidentReset.Written ((ServiceResidentReset.prime endAt).r RSP) p := by
    have lo := post.stack.lo
    have hi := post.stack.hi
    unfold ServiceResidentReset.Written
    omega
  have clear : ¬ ServicePilotKeptMasked.Masked p := by
    unfold ServicePilotKeptMasked.Masked
    omega
  exact (frame p away).trans ((post.frame p away).symm.trans
    (ServicePilotRestoreRaw.off result a.target.cpu.m.mem clear).symm)

#print axioms reset_at

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
