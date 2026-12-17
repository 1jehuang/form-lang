import FormLang.Architecture.ServiceResidentRejoinUnique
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
variable {ps : List Weave.Action} {ds : List Hardware.ServiceDma.Reply}

/-- One traversal of a mixed script from this paid occurrence to the
actual pre-send frontier. The CPU of the reference publication does not
serve as an input to the second reset or to the publication. -/
structure Arrival (pulses : List ServiceResidentBus.Pulse) (answers : List Hardware.ServiceDma.Reply)
    (nonce : Nat) (x : XSt) (item : Entry) (ref : XSt)
    (job : Visit ram (f i) q rep.target.cpu out n u z next o v w)
    (ps : List Weave.Action) (ds : List Hardware.ServiceDma.Reply) (h : Mark) (y t pub : XSt) : Prop where
  played : Weave.Play ram (f i).setup (Interrupt.start (f i).setup rep.target.cpu q u) ps h ds
  link : Link (f := f) (i := i) (rep := rep) (Weave.history pulses ps) (answers ++ ds) nonce x item ref job h y
  reset : Reset rep q h y t
  publish : Answer.Publication (resumed rep t) item pub

/-- This is a characterization, not an assumption that the guest returns.
Extra requests, even after the last instruction, use neither budget. -/
theorem arrive (work : Resume.Work ram f nonce i x item rep)
    (jump : Resume.Jump ram (f i) x item rep q out ref n)
    (paid : Weave.Paid (rep := rep) pulses answers nonce item job) (ps : List Weave.Action) :
    (∃ ds h y t pub, Arrival (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job ps ds h y t pub) ↔
      Weave.ticks ps = n ∧ Weave.count ps < 3 := by
  have live := Weave.Live.of_visit job
  constructor
  · rintro ⟨ds,h,y,t,pub,b⟩
    have steps := b.played.cost.1
    change h.index = 0 + Weave.ticks ps at steps
    rw [Nat.zero_add,b.link.exit.atRet] at steps
    exact ⟨steps.symm,((live.can_play ps).mp ⟨_,_,b.played⟩).2⟩
  · rintro ⟨ticks,count⟩
    obtain ⟨h,ds,path,_⟩ := live.progress (ps := ps)
      (by change 0 + Weave.ticks ps ≤ n; simp [ticks]) count
    have atRet := path.cost.1
    change h.index = 0 + Weave.ticks ps at atRet
    rw [Nat.zero_add,ticks] at atRet
    obtain ⟨y,exit,_⟩ := paid.complete path atRet
    have l : Link (f := f) (i := i) (rep := rep) (Weave.history pulses ps) (answers ++ ds)
        nonce x item ref job h y := ⟨work,jump,⟨_,_,path⟩,exit⟩
    obtain ⟨t,r⟩ := l.reset
    obtain ⟨pub,a⟩ := l.publish r
    exact ⟨_,_,_,_,_,path,l,r,a⟩

theorem Arrival.unique (b : Arrival (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job ps ds h y t pub)
    {es e y' t' pub'} (other : Arrival (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job ps es e y' t' pub') :
    ds = es ∧ h = e ∧ y = y' ∧ t = t' ∧ pub = pub' := by
  obtain ⟨rfl,rfl⟩ := b.played.unique other.played
  exact ⟨rfl,rfl,b.link.unique b.reset b.publish other.link other.reset other.publish⟩

#print axioms arrive
#print axioms Arrival.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
