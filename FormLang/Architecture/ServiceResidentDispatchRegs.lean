import FormLang.Architecture.ServiceResidentAdmission

namespace FormLang.Architecture.ServiceResidentWitnessElf.Admission
open Backend.X64 ServiceResidentStage

/-- Closed under both outcomes of the staging branches, including the copy back edge. -/
private inductive Site : Nat → Prop where
  | test : Site 0x11e6cb
  | skip : Site 0x11e6ce
  | init : Site 0x11e6d0
  | read : Site 0x11e6d2
  | write : Site 0x11e6d7
  | inc : Site 0x11e6df
  | cmp : Site 0x11e6e3
  | back : Site 0x11e6e6
  | base : Site 0x11e6e8
  | arg : Site 0x11e6ee
  | len : Site 0x11e6f2
  | gas : Site 0x11e6f5
  | shr : Site 0x11e6f8
  | save9 : Site 0x11e6fc
  | ptr : Site 0x11e701
  | save8 : Site 0x11e704
  | save10 : Site 0x11e709
  | call : Site 0x11e70e
  | entry : Site 0x10040f

private theorem stageStep {p op fall} (x : XSt) (atSite : Site p)
    (f : fetch p = some (op,fall)) : Site (op.rip x fall) ∧
    (op.exec x fall).r 13 = x.r 13 ∧ (op.exec x fall).r 5 = x.r 5 ∧ (op.exec x fall).r 14 = x.r 14 := by
  have stop : fetch 0x10040f = none := rfl
  cases atSite <;>
    simp only [sites.test, sites.skip, sites.init, sites.read, sites.write, sites.inc,
      sites.cmp, sites.back, sites.base, sites.arg, sites.len, sites.gas, sites.shr,
      sites.save9, sites.ptr, sites.save8, sites.save10, sites.call, stop] at f <;>
    cases f <;> refine ⟨?_,rfl,rfl,rfl⟩ <;> simp only [Op.rip] <;> first | constructor | split <;> constructor

private theorem stageRegs {p x dest y n} (path : ServiceResidentStage.Trace p x dest y n) (s : Site p) :
    y.r 13 = x.r 13 ∧ y.r 5 = x.r 5 ∧ y.r 14 = x.r 14 := by
  induction path with
  | done => exact ⟨rfl,rfl,rfl⟩
  | @step p x op fall pc dest y n f jump _ ih =>
    obtain ⟨next,a,b,h⟩ := stageStep x s f
    obtain ⟨c,d,g⟩ := ih (jump ▸ next)
    exact ⟨c.trans a,d.trans b,g.trans h⟩

private theorem fillRegs (x : XSt) (ps : List Nat) :
    (ServicePilotResetHits.fills x ps).r = x.r := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    unfold ServicePilotResetHits.fills at *
    rw [List.foldl_cons,ih]
    rfl

private theorem issued (x : XSt) (i : Nat) :
    (issue x i).r RSP = x.r RSP ∧ (issue x i).r 13 = x.r 13 ∧ (issue x i).r 5 = x.r 5 ∧ (issue x i).r 14 = x.r 14 := by
  unfold issue
  cases choose x i <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- A completed invocation restores the caller registers from the handoff input. -/
theorem invoke_regs {ram q x c device u z out n y}
    (hand : ServiceResidentStage.Handoff q x c)
    (e : Preemption.Invocation ram q c device u z out n)
    (result : ServiceResidentReset.Complete q x c out y) :
    let v := ServicePilotRestoreRaw.raw y c.m.mem
    v.r RSP = x.r RSP ∧ v.r 13 = x.r 13 ∧ v.r 5 = x.r 5 ∧ v.r 14 = x.r 14 := by
  obtain ⟨a,b,h⟩ := stageRegs hand.path .test
  have m : out.r 13 = c.r 13 := e.result.regs 2 (by decide)
  have o : out.r 5 = c.r 5 := e.result.regs 5 (by decide)
  have saved : out.r 14 = c.r 14 := e.result.regs 1 (by decide)
  have prime : (ServiceResidentReset.prime out).r = out.r := fillRegs out _
  change y.r RSP = _ ∧ y.r 13 = _ ∧ y.r 5 = _ ∧ y.r 14 = _
  rw [result.sp,result.post.regs 13 (by decide),result.post.regs 5 (by decide),
    result.post.regs 14 (by decide),prime,m,o,saved,a,b,h]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem runRegs {ram x i device d r y k} (path : Run ram x i device d r y k) :
    y.r RSP = x.r RSP ∧ y.r 13 = x.r 13 ∧ y.r 5 = x.r 5 ∧ y.r 14 = x.r 14 := by
  cases path with
  | reject | cancel => exact issued x i
  | invoke hand e result =>
    obtain ⟨sp,mask,owner,failure⟩ := issued x i
    obtain ⟨a,b,g,h⟩ := invoke_regs hand e result
    exact ⟨a.trans sp,b.trans mask,g.trans owner,h.trans failure⟩

/-- The projected service preserves the controller stack pointer, live mask
and owner index exactly, without range assumptions on the incoming registers. -/
theorem Run.caller {ram x i device d r y k} (path : Run ram x i device d r y k) :
    y.r RSP = x.r RSP ∧ y.r 13 = x.r 13 ∧ y.r 5 = x.r 5 := by
  obtain ⟨sp,mask,owner,_⟩ := runRegs path
  exact ⟨sp,mask,owner⟩

/-- Every admission outcome preserves the controller's failure register. -/
theorem Run.failureReg {ram x i device d r y k} (path : Run ram x i device d r y k) :
    y.r 14 = x.r 14 := (runRegs path).2.2.2

#print axioms invoke_regs
#print axioms Run.caller
#print axioms Run.failureReg
end FormLang.Architecture.ServiceResidentWitnessElf.Admission
