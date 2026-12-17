import FormLang.Architecture.ServiceResidentRepeatView
import FormLang.Architecture.ServiceResidentRepeatScanCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)

theorem Leg.keep {ram origin h i count bank s u w b j y v f o}
    (a : Leg ram origin h i count bank s u w b j y v f o) :
    Protected o.entry.frame.owner (machine v) o.sel := by
  intro p off outside _
  refine (a.pick.frame.keep p outside off).trans ?_
  have ne : p ≠ 0x11af88 := by unfold Scheduler.Private at off; omega
  obtain ⟨c, ax, dx, z, flag, _, rfl, rfl⟩ := a.loaded.scan.link
  change c.base.m.mem p = X86.upd c.base.m.mem 0x11af88 0x11e550 p
  simp [X86.upd, ne]

theorem Leg.before {ram origin h i count bank s u w b j y v f o}
    (a : Leg ram origin h i count bank s u w b j y v f o)
    (ie : Bool) (irq : Mask.Supply) {k q}
    (run : drive origin ie u w irq k (enter v) = some q) (lt : k < o.scan) :
    ∃ z, Slice v o.entry.frame.owner (o.span-k) q z := by
  obtain ⟨r, path, kept, _⟩ := a.scan_cut ie u w irq k lt
  cases Option.some.inj (run.symm.trans path)
  refine ⟨r.cpu, rfl, ?_, trivial⟩
  intro p off outside _
  apply kept p off
  intro eq
  subst p
  exact outside (by unfold Scheduler.GP; decide)

#print axioms Leg.keep
#print axioms Leg.before
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
