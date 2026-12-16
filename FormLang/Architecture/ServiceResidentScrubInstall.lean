import FormLang.Architecture.ServiceResidentState

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf

theorem installed {mem x h} (valid : Sys.KResident.Header.Valid h)
    (armed : ServiceResidentWitnessElf.Startup.Armed mem x) (a : Nat)
    (loc : a < 0x101000 ∨ (0x11e000 ≤ a ∧ a < 0x11f000)) :
    (Controller.start x h).m.mem a = x.m.mem a := by
  have e := BootBank.boot valid armed
  unfold Controller.start
  rw [Scheduler.install_frame _ a (by unfold Scheduler.GP; omega),
    Prologue.frame e.sp a (by omega), e.frame a (by omega) (by omega)]

theorem scheduled {x y} (f : Scheduler.Frame x y) (a : Nat)
    (loc : a < 0x101000 ∨ (0x11e000 ≤ a ∧ a < 0x11f000)) :
    y.m.mem a = x.m.mem a :=
  f.keep a (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)

theorem received {h s b x} (ok : Sys.KResident.Batch.Valid h s b) (hi : s.cursor < 16)
    (empty : Intake.Pending x []) (a : Nat)
    (loc : a < 0x101000 ∨ (0x11e000 ≤ a ∧ a < 0x11f000)) :
    (Controller.intake x b).m.mem a = x.m.mem a :=
  (scheduled (Scheduler.activate_frame (Intake.receive x b) b.mask) a loc).trans
    ((Intake.load ok hi empty).2.2 a (by omega))

end FormLang.Architecture.ServiceResidentWipe.Scrub
