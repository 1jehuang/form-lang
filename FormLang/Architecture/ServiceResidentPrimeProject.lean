import FormLang.Architecture.ServiceResidentPrimeStep
import FormLang.Architecture.ServiceResidentPrimeTable
import FormLang.Architecture.ServiceResidentAbortHeaderStack
import FormLang.Architecture.ServiceResidentState

/-! Memory projections of the fixed CALL and ring setup. Only scheduler-page
agreement survives the later header and prologue stores. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime
open Backend.X64

theorem entry (x : XSt) (stack : x.r RSP = 0x11b020) :
    (finish (start x)).mem = (ServiceResident.Abort.Early.entry x).m.mem := by
  unfold ServiceResident.Abort.Early.entry
  rw [← install]
  change linked (called (start x)) 16 = linked (Return.callMem x) 16
  rw [Return.callMem, stack]
  rfl

theorem online {ram x} (boot : Startup.Armed ram x) {h : Sys.KResident.Header}
    (valid : h.Valid) (a : Nat) (gp : Scheduler.GP a) :
    (finish (start x)).mem a = (Controller.start x h).m.mem a := by
  have e := BootBank.boot valid boot
  rw [entry x boot.stack, ServiceResident.Abort.Early.entry, Controller.start,
    ← install, ← install]
  refine congr_gp ?_ a gp
  intro b hb
  unfold Scheduler.GP at hb
  change Return.callMem x b = (Prologue.save (BootBank.start x h)).m.mem b
  rw [Prologue.frame e.sp b (by omega), e.frame b (by omega) (by omega)]
  exact (Return.call boot.stack).2.2.2 b (by omega)

theorem table (x : XSt) (stack : x.r RSP = 0x11b020) :
    Scheduler.Table { x with m := {x.m with mem := (finish (start x)).mem} }
      (Sys.Kernel.rec 15) 0 := by
  have project (w : XSt) : Scheduler.Table
      { x with m := {x.m with mem := (Scheduler.install w).m.mem} } (Sys.Kernel.rec 15) 0 :=
    (Scheduler.installed w).transport fun _ _ => rfl
  rw [entry x stack, ServiceResident.Abort.Early.entry]
  exact project _

#print axioms entry
#print axioms online
#print axioms table

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
