import FormLang.Architecture.ServiceResidentRing

namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 ServiceResidentWitnessElf
open ServiceResidentImage (offset)

/-- MOV [RSP+8],R14D, CALL SCHED, MOV ECX,[RSP+8]. -/
theorem reload_site :
    (resident.extract (offset 0x11eb0f) (offset 0x11eb1d) ==
      (⟨#[0x44,0x89,0x74,0x24,8, 0xe8,0x27,1,0,0, 0x8b,0x4c,0x24,8]⟩ : ByteArray)) = true := by
  rw [checked_slice]
  decide +kernel

/-- The controller's private spill lies above both the CALL word and the
scheduler's save slots. Only the low dword is read after RET. -/
theorem spill {x y m c} (a : Scheduler.Miss x y m c) (sp : x.r RSP = 0x11af90) :
    y.m.mem 0x11af98 % 2^32 = x.r 14 % 2^32 := by
  obtain ⟨u,w,run,_,rfl⟩ := a.call.path
  have e := Scheduler.entered .idle sp
  have keep : w.m.mem 0x11af98 = (Scheduler.enter .idle x).m.mem 0x11af98 := by
    apply run.frame _ _ (by decide)
    unfold Sys.KReady.X64.outside
    rw [e.sp]
    decide
  have pre : (Scheduler.arguments .idle x).r RSP - 8 = 0x11af88 := by
    change x.r RSP - 8 = _
    rw [sp]
  have push : Dispatch.Low.Hit (Scheduler.arguments .idle x).m
      ((Scheduler.arguments .idle x).r RSP - 8) true := by
    rw [pre]
    exact (Scheduler.warm (Scheduler.spill .idle x)).stack _ (by decide) (by decide) true
  obtain ⟨_,_,_,mem,_⟩ := BootCallSite.call_step _ (Scheduler.Site.idle.pc + 5) push
  rw [pre] at mem
  change w.m.mem 0x11af98 % 2^32 = _
  rw [keep,Scheduler.enter,mem,X86.upd,ite_eq_right (by decide)]
  change (x.m.mem 0x11af98 / 2^32 * 2^32 + x.r 14 % 2^32) % 2^32 = _
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_mod]

#print axioms reload_site
#print axioms spill
end FormLang.Architecture.ServiceResident.Abort
