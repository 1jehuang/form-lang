import FormLang.Architecture.ServiceResidentExpired

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open Backend.X64 Backend.X64.Dispatch BootInterrupt ServicePilotPrefixTimer
open ServiceResidentWitnessElf
open ServicePilotWitnessElf (pilot)
open ServicePilotDeliveredAD (primeAD_off)

private theorem outsideSave {x : XSt} (inc : Incoming x false) (a : Nat)
    (outside : a < frame false ∨ frame false + 176 ≤ a) :
    (save x).m.mem a = x.m.mem a := by
  have sp : (cld x).r RSP = frame false + 120 := inc.sp
  have kb : X86.KBASE = 140737488355328 := by decide
  have sk : BootWrapped.stack false = 0x10cf48 := by decide
  have hits (k) (hk : k < regs.length) :
      Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp, ServicePilotDenied.frame_val]; change k < 15 at hk
    apply same_page (inc.stackPage true) (by rw [kb]; omega)
    unfold X86.vpn; rw [sk]; omega
  have pr := Low.pushes regs (cld x) (by decide) (by rw [sp, ServicePilotDenied.frame_val]; decide) hits
  have rest := pr.2.2.1
  have len : 8 * regs.length = 120 := rfl
  rw [sp, len] at rest
  unfold save
  exact rest a (by omega)

/-- Refusing the timer preserves the low and high resident instruction bytes. -/
theorem refusal {x o : XSt} {v gf irr}
    (ready : BootCacheWalk.Ready pilot .a x.m) (d : TimerGate.Delivered x v gf irr)
    (handler : ServicePilotHandler.handle ServiceResidentWitnessElf.resident (entry x v gf) = some ⟨.retire,true,0⟩)
    (stop : ServicePilotExitBridge.Expired ServiceResidentWitnessElf.resident (entry x v gf) o)
    (a : Nat) (loc : a < 0x101000 ∨ (0x11e000 ≤ a ∧ a < 0x11f000)) : o.m.mem a = x.m.mem a := by
  obtain ⟨sup,ctx⟩ := ServicePilotExitBridge.primed_warm (Same.ready ready)
  obtain ⟨w,call⟩ := ServicePilotExitBridge.issued_probe (irq := entry x v gf) resident_checks.handler
    (sup.saved ctx (BootGate.trap .timer v gf)) d.saved handler
  have eq : w = o := congrArg Prod.snd (Option.some.inj (call.issued.symm.trans stop.issued))
  subst w
  rw [call.memory a (by omega) (by change a ≠ 0x109000 + 40; omega)]
  have outside : a < frame false ∨ frame false + 176 ≤ a := by
    rw [ServicePilotDenied.frame_val]; omega
  rw [outsideSave d.incoming a outside, entry,
    ServicePilotDenied.install_mem _ _ a (by unfold current; omega) outside]
  exact primeAD_off ready false (by
    intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega)

end FormLang.Architecture.ServiceResidentWipe.Scrub
