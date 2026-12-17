import FormLang.Architecture.ServiceResidentRejoinAnswerFrame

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

theorem Link.pool (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) :
    Reclaim.Object pub.m.mem ∧ pub.m.mem 0x109000 = 0 ∧
    ∀ p, 0x100000 ≤ p → p < 0x101000 → pub.m.mem p = rep.pub.m.mem p := by
  have frame : ∀ p, 0x100000 ≤ p → p < 0x101000 →
      pub.m.mem p = (ServiceResidentReset.prime y).m.mem p := by
    intro p lo hi
    have stack := r.post.stack.lo
    refine (table a p (by omega)).trans ?_
    refine (ServicePilotRestoreRaw.off t _ (by unfold ServicePilotKeptMasked.Masked; omega)).trans ?_
    exact r.post.frame p (by unfold ServiceResidentReset.Written; omega)
  refine ⟨Rejoin.object (l.image r).1 frame, (table a _ (by decide)).trans (clean r).2.1.token, ?_⟩
  intro p lo hi
  obtain ⟨_, _, inv⟩ := l.jump.ran
  refine (frame p lo hi).trans ((l.fills.off p ?_).trans ((l.low p lo hi).trans ?_))
  · intro tbl
    cases tbl <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  have prior : rep.pub.m.mem p = rep.result.m.mem p :=
    (l.work.publish.stable l.work.publish.path.run).2.2 p (by omega) (by omega)
  rw [prior, l.jump.restored]
  have stack := l.jump.complete.post.stack.lo
  symm
  refine (ServicePilotRestoreRaw.off ref _ (by unfold ServicePilotKeptMasked.Masked; omega)).trans ?_
  exact (l.jump.complete.post.frame p (by unfold ServiceResidentReset.Written; omega)).trans
    (Reclaim.guest_low p hi inv)

theorem Link.literals (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub)
    (lit : Renew.Literal rep.pub.m.mem) (mark : Notify.Marker rep.pub.m.mem) :
    Renew.Literal pub.m.mem ∧ Notify.Marker pub.m.mem := by
  have same := (l.pool r a).2.2
  refine ⟨Eq.trans ?_ lit, mark.keep (same _ (by decide) (by decide))⟩
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [same _ (by omega) (by omega)]

#print axioms Link.pool
#print axioms Link.literals

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
