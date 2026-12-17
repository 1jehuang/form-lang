import FormLang.Architecture.ServiceResidentRejoinStage
import FormLang.Architecture.ServiceResidentRejoinInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
variable {ram m : Bytes} {q : Request} {u v : St}
  {c next z o out x y w t : XSt} {dev : Device} {n k pc i j p : Nat}
  {item : Entry} {rep : Resume.Report} {h : Mark}

private theorem point (m : Bytes) (p : Nat) (e : x.m.mem p = y.m.mem p) :
    (put m x).m.mem p = (put m y).m.mem p := by
  simp only [put, Burst.machine, Burst.merge, e]

/-- Move the comparison context of the original staging path. This uses
the trace's checked operand bounds, including the call and byte spill.
There is no second staging execution on the live machine. -/
theorem handoff (m : Bytes) (r : ServiceResidentStage.Ready x)
    (d : Transfer.Entered ram dev item q x c y j) :
    ServiceResidentStage.Handoff q (put m x) (put m c) := by
  have lo := r.lo
  have hi := r.hi
  have h := d.call
  refine ⟨path m d.paid.slot d.paid.small d.path, input m h,h.sp,?_,?_,?_,?_,?_,
    point m _ h.counter,h.bound,?_,h.pointer,fun p le => point m _ (h.below p le)⟩
  · exact (word m c (p := x.r RSP-8) (by unfold reserved; omega)).trans h.ra
  · exact (word m c (p := x.r RSP+40) (by unfold reserved; omega)).trans h.save9
  · exact (word m c (p := x.r RSP+24) (by unfold reserved; omega)).trans h.save10
  · exact (byte m c (p := x.r RSP+39) (by unfold reserved; omega)).trans h.save8
  · exact fun p hp off => point m _ (h.frame p hp off)
  · exact fun p hp top => point m _ (h.saved p hp top)

#print axioms handoff

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
