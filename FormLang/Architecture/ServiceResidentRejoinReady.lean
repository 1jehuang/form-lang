import FormLang.Architecture.ServiceResidentRejoinLink
import FormLang.Architecture.ServiceResidentRejoinTables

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

theorem clean (r : Reset rep q h y t) :
    ServiceResidentStage.Ready (resumed rep t) ∧
    ServicePilotRecurring.Cleared (resumed rep t) ∧
    (∀ a, 0x11b900 ≤ a → a < 0x11c100 → Scrub.Low.byte (resumed rep t) a = 0) ∧
    ServicePilotRecurring.counter (resumed rep t) =
      (ServicePilotRecurring.counter rep.charged + 1) % W64 ∧
    (resumed rep t).m.mem 0x113000 = y.m.mem 0x113000 := by
  unfold resumed
  rw [← raw_same (bytes h.cpu) rep.target.cpu t]
  refine ⟨r.reenter, r.erased, r.clean, ?_, r.idle⟩
  rw [r.count]
  unfold ServicePilotRecurring.counter
  rw [word _ rep.charged (show reserved 0x117018 by unfold reserved; omega)]

theorem held (r : Reset rep q h y t) (a : Nat) (lo : 0x11b020 ≤ a) (hi : a < 0x800000)
    (away : a < 0x11b900 ∨ 0x11c100 ≤ a) :
    (resumed rep t).m.mem a = rep.charged.m.mem a := by
  unfold resumed
  rw [← raw_same (bytes h.cpu) rep.target.cpu t, r.frame a lo away]
  exact word _ _ (by unfold reserved; omega)

#print axioms clean
#print axioms held

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
