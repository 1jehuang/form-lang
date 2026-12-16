import FormLang.Architecture.ServiceResidentMaskPark

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentIdle
open ServicePilotTimerDeliver (pick)

private theorem masked (irr : Nat → Bool) (h : irr 0 = false) : pick 32 0xfe irr = none := by
  simp [pick, show List.range 8 = [0,1,2,3,4,5,6,7] by rfl, h, Nat.testBit]

private theorem unselected (irq : Hardware.DeviceBoundary.Irq)
    (off : ¬(irq.enabled ∧ irq.pending 32)) : choose resident irq = none := by
  unfold choose
  cases en : irq.enabled with
  | false => rfl
  | true =>
    have ports := (ServiceResidentImage.parts resident_image).2.2.1
    simp only [ServiceResidentImage.startup, Bool.and_eq_true] at ports
    rw [ServicePilotPorts.trace ports.1.2]
    change pick 32 0xfe (fun i => irq.pending (Fin.ofNat 256 (32+i))) = none
    apply masked
    change irq.pending 32 = false
    exact Bool.eq_false_iff.mpr (fun p => off ⟨en,p⟩)

theorem blocked {s : S} {st d : Status} {f : Supply} (k : Parked s)
    (none : ¬Offered f (s.reads-1)) : advance st d f s = Option.none := by
  rw [advance, ite_eq_left k.pc, wakeAt]
  cases e : f (s.reads-1) with
  | none => rfl
  | some irq =>
    have h := unselected irq (fun p => none ⟨irq,e,p⟩)
    rw [Option.bind_some]
    unfold resume interrupt
    simp only [h, Option.bind_eq_bind, Option.bind, ite_self]

theorem no_resume {s : S} {st d : Status} {f : Supply} (k : Parked s)
    (none : ¬Offered f (s.reads-1)) (n : Nat) : follow st d f (n+1) s = Option.none := by
  rw [follow, blocked k none]
  rfl

#print axioms blocked
#print axioms no_resume

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
