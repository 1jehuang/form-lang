import FormLang.Architecture.ServiceResidentRejoinFront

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
private theorem fillRegs (x : XSt) (ps : List Nat) :
    (ServicePilotResetHits.fills x ps).r = x.r := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    unfold ServicePilotResetHits.fills at *
    rw [List.foldl_cons,ih]
    rfl

theorem Link.ports (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) (a : Answer.Publication (resumed rep t) item pub) :
    Transmit.Ports pub ∧ pub.r RSP = rep.pub.r RSP ∧
    ∀ j ∈ [5,13,14,15], pub.r j = rep.pub.r j := by
  have actual := a.path.regs
  have prior := l.work.publish.path.regs
  rw [Answer.entry_cpu] at actual prior
  have transfer (j : Nat) (eq : (resumed rep t).r j = rep.result.r j)
      (a0 : j ≠ 0) (a2 : j ≠ 2) (a6 : j ≠ 6) (a8 : j ≠ 8) : pub.r j = rep.pub.r j :=
    (actual j a0 a2 a6 a8).trans (eq.trans (prior j a0 a2 a6 a8).symm)
  have uart (j : Nat) (hj : j = 3 ∨ j = 12) : pub.r j = rep.pub.r j := by
    refine transfer j ?_ ?_ ?_ ?_ ?_ <;> try (rcases hj with rfl | rfl <;> decide)
    rw [l.jump.restored]
    obtain ⟨_,_,inv⟩ := l.jump.ran
    have atIndex (k : Nat) (hk : k < ServicePilotReturn.order.length) :=
      (l.exit.returned.regs k hk).trans (inv.result.regs k hk).symm
    change t.r j = ref.r j
    rw [r.post.regs j (by rcases hj with rfl | rfl <;> decide),
      l.jump.complete.post.regs j (by rcases hj with rfl | rfl <;> decide),
      ServiceResidentReset.prime, ServiceResidentReset.prime, fillRegs, fillRegs]
    rcases hj with rfl | rfl
    · exact atIndex 4 (by decide)
    · exact atIndex 3 (by decide)
  obtain ⟨sp,keep⟩ := l.saved r
  refine ⟨⟨(uart 3 (by decide)).trans l.work.source.live.1,
    (uart 12 (by decide)).trans l.work.source.live.2⟩,
    transfer RSP sp (by decide) (by decide) (by decide) (by decide), ?_⟩
  intro j hj
  apply transfer j (keep j hj) <;> simp at hj <;> omega

#print axioms Link.ports
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
