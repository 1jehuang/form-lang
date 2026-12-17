import FormLang.Architecture.ServiceResidentBurst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Inactive)
open Interrupt (Mark Located)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u v : St}
  {c next z o y : XSt} {b n left : Nat} {a : Mark} {cl : SafeCall ram s c q next b u z o n}

/-- A fresh restoration preserves the reference instruction in the resident projection. -/
theorem reload (loc : Located cl a) (r : Fresh left a.cpu y)
    (ok : ServicePilotTickIret.Allowed v) (cs : v.cs = 0x23) (ss : v.ss = 0x1b)
    (off : Inactive y) : Located cl ⟨v, a.pc, y, a.index, left⟩ := by
  cases loc with
  | first _ _ seg =>
    have sync : Sync left a.cpu y :=
      ⟨r.agrees, r.ready, by rw [r.empty]; exact ServicePilotTickPages.cold,
        r.key, r.job, fun tag _ => congrFun r.empty tag, r.record, r.peer,
        r.controller, r.budget, r.idle, r.privateEq⟩
    exact .afterTick ⟨ServicePilotTickReplay.here cl seg sync, ok, cs, ss, off⟩
  | afterTick point =>
    exact .afterTick ⟨ServicePilotTickReplay.here cl point.matched.reference
      (point.matched.sync.again r), ok, cs, ss, off⟩

#print axioms reload

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
