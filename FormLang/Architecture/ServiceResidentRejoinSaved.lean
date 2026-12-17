import FormLang.Architecture.ServiceResidentRejoinLink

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

private theorem fillRegs (x : XSt) (ps : List Nat) :
    (ServicePilotResetHits.fills x ps).r = x.r := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    unfold ServicePilotResetHits.fills at *
    rw [List.foldl_cons,ih]
    rfl

theorem Link.saved (l : Link (f := f) (i := i) (rep := rep) pulses answers nonce x item ref job h y)
    (r : Reset rep q h y t) : (resumed rep t).r RSP = rep.result.r RSP ∧
    ∀ k ∈ [5,13,14,15], (resumed rep t).r k = rep.result.r k := by
  rw [l.jump.restored]
  constructor
  · exact r.sp.trans l.jump.complete.sp.symm
  obtain ⟨_,_,inv⟩ := l.jump.ran
  intro k hk
  have same : y.r k = out.r k := by
    have atIndex (j : Nat) (hj : j < ServicePilotReturn.order.length) :
        y.r ServicePilotReturn.order[j] = out.r ServicePilotReturn.order[j] :=
      (l.exit.returned.regs j hj).trans (inv.result.regs j hj).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact atIndex 5 (by decide)
    · exact atIndex 2 (by decide)
    · exact atIndex 1 (by decide)
    · exact atIndex 0 (by decide)
  change t.r k = ref.r k
  rw [r.post.regs k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide),
    l.jump.complete.post.regs k (by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide),
    ServiceResidentReset.prime, ServiceResidentReset.prime, fillRegs, fillRegs, same]

#print axioms Link.saved
end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
