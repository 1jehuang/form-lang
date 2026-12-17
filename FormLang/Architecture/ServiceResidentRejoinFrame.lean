import FormLang.Architecture.ServiceResidentWeave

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

/-- For the proof-side comparison frame only. A protected word or byte
is unchanged, and stores to such words commute with exterior replacement. -/
theorem word (m : Bytes) (x : XSt) (hp : reserved p) :
    (put m x).m.mem p = x.m.mem p :=
  Burst.inside m _ hp

theorem byte (m : Bytes) (x : XSt) (hp : reserved p) :
    Scrub.Low.byte (put m x) p = Scrub.Low.byte x p := by
  unfold Scrub.Low.byte
  rw [word m x (show reserved (cell p) by unfold reserved at *; unfold cell; omega)]

theorem store (m : Bytes) (x : XSt) (hp : reserved p) (v : Nat) :
    (put m x).setM p v = put m (x.setM p v) := by
  simp only [put, Burst.machine, XSt.setM, Burst.update m _ hp]

#print axioms word
#print axioms byte
#print axioms store

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
