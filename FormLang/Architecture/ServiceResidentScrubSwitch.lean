import FormLang.Architecture.ServicePilotTickSwitch
import FormLang.Architecture.ServicePilotProbeResume

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open Backend.X64 Sys.KBootPages
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotWitnessElf (pilot)
open ServicePilotTickReturn (Returned)
open ServicePilotTickReturn renaming post → reloadState
open ServicePilotPrefixTimer (supervisor)
open ServicePilotTickUser (user)
open ServicePilotDenied (TableByte frame_val)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {tick : ServicePilotTickSwitch.Tick}
  {x w : XSt} {pc left : Nat} {v u : St} {gf : Nat → Nat}

/-- Low bytes avoid both the timer writes and the A/D table updates. -/
private theorem loaded_low {h d : XSt} {t : X86.MSt} {irr : Nat → Bool}
    (r : Returned x pc v gf irr h d left) (ld : ServicePilotTickPath.Loaded x pc (reloadState d) t)
    (ready : BootCacheWalk.Ready pilot .a x.m) (a : Nat) (ha : a < 0x101000) :
    (user t u).m.mem a = x.m.mem a := by
  have outside : ServicePilotTickDispatch.Outside a := by
    rw [ServicePilotTickDispatch.Outside,
      show BootWrapped.stack false = 0x10cf48 by decide,
      show 8*BootPair.result = 0x101130 by decide,
      show 8*BootPair.slot false = 0x109000 by decide]
    omega
  have same : (user t u).m.mem = (reloadState d).m.mem := ld.memory
  rw [same, reloadState, r.dispatch.outside a outside,
    r.charged.outside a (by rw [frame_val]; omega)
      (by rw [show BootPair.token false = 0x109000 by decide]; omega)]
  refine Eq.trans (b := (supervisor x).m.mem a) ?_ ?_
  · exact ServicePilotDenied.install_mem (supervisor x) (BootGate.trap .timer v gf) a
      (by unfold BootInterrupt.current; omega) (by rw [frame_val]; omega)
  exact ServicePilotDeliveredAD.primeAD_off ready false (by
    intro tenant; cases tenant <;> simp only [TableByte, root] <;> omega)

theorem switch_low (sw : ServicePilotTickSwitch.Switch ram s tick v pc x left w u)
    (ready : BootCacheWalk.Ready pilot .a x.m) (a : Nat) (ha : a < 0x101000) :
    w.m.mem a = x.m.mem a := by
  obtain ⟨h,d,t,r,ld,_,rfl⟩ := sw.path
  exact loaded_low r ld ready a ha

theorem resume_low (sw : ServicePilotProbeResume.Resumed ram v x left gf tick w u)
    (ready : BootCacheWalk.Ready pilot .a x.m) (a : Nat) (ha : a < 0x101000) :
    w.m.mem a = x.m.mem a := by
  obtain ⟨h,d,t,r,ld,_,rfl⟩ := sw.path
  exact loaded_low r ld ready a ha

end FormLang.Architecture.ServiceResidentWipe.Scrub
