import FormLang.Architecture.ServiceResidentRejoinAnswerCut
import FormLang.Architecture.ServiceResidentRejoinResetCut
import FormLang.Architecture.ServiceResidentRejoinDrive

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
variable {f : Controller.Inputs} {nonce : Nat} {ref : XSt}
  {pulses : List ServiceResidentBus.Pulse} {answers : List Hardware.ServiceDma.Reply}
  {job : Visit ram (f i) q rep.target.cpu out n u z next o v w}
variable {pub : XSt}
open Resume (Quiet returned writing stop OnReset OnAnswer)
variable {origin : XSt} {ie : Bool} {st data : ServicePilotWirePoll.Status} {irq : Mask.Supply}
  {io : Repeat.Channels} {ph : Resume.Phase}

/-- Every defined clock cut, including the point of raw table restoration.
The prefix and remaining suffix are valid even if later tape bytes differ. -/
theorem Link.cuts (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    (run : Resume.drive origin ie st data irq k (returned io rep.target.cpu y) = some ph) :
    k ≤ 4126 + writing item ∧
    ((k ≤ 4126 ∧ OnReset (updated rep t pub) y t io k ph) ∨
      ∃ j, k = 4126 + j ∧ OnAnswer ram nonce item (updated rep t pub) io j ph) ∧
    Quiet k (returned io rep.target.cpu y) ph ∧
    Quiet (4126 + writing item - k) ph (stop io (updated rep t pub)) := by
  have total := l.quiet r a io
  have last : Resume.Final (stop io (updated rep t pub)) := Or.inr rfl
  have bound := (Resume.exact_time (total origin ie st data irq) last k).1.mp
    (by rw [run]; exact nofun)
  have tail (start : Quiet k (returned io rep.target.cpu y) ph) :
      Quiet (4126 + writing item - k) ph (stop io (updated rep t pub)) :=
    fun o f s d b => (Resume.exact_time (total o f s d b) last k).2.2 _ (start o f s d b)
  by_cases le : k ≤ 4126
  · obtain ⟨_,path,view⟩ := l.reset_at r pub io k le
    cases Option.some.inj (run.symm.trans (path origin ie st data irq))
    exact ⟨bound,.inl ⟨le,view⟩,path,tail path⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
    obtain ⟨p,path,view⟩ := l.answer_at r a io j (by omega)
    have start : Quiet (4126+j) (returned io rep.target.cpu y) p :=
      fun o f s d b => Resume.link (l.restore r io o f s d b) (path o f s d b)
    cases Option.some.inj (run.symm.trans (start origin ie st data irq))
    exact ⟨bound,.inr ⟨j,rfl,view⟩,start,tail start⟩

#print axioms Link.cuts

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
