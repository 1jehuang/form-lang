import FormLang.Architecture.ServiceHandoff

/-! INT 129 from completed low user execution to the normalized saved vector
and reporting words, in either slot. The supervisor and user projections share
all physical memory at transfer. Descriptor/translation context, metadata and
an installed user CS remain explicit machine-boundary assumptions. -/
namespace FormLang.Architecture.ServiceExitGate
open Backend.X64 Guest BootInterrupt BootPair ServiceHandoff ServiceCertificate

/-- Only the CPU view changes on the switch to kernel mode. -/
def supervisor (kernel user : XSt) : XSt :=
  {kernel with m := {kernel.m with mem := user.m.mem}}

structure ContextAt (b : Image) (i : Bool) (s : XSt) : Prop extends Context s i where
  root : s.m.mem (token i + 8) = s.m.cr3
  other : s.m.mem (token i + 16) = token (!i)
  metadata : BootTraceSample.Metadata s i b

private theorem installed_exit {b i s} (c : ContextAt b i s) (t : Trap) :
    Incoming (install s i t) i ∧ BootTraceSample.Metadata (install s i t) i b ∧
    (install s i t).m.mem ((install s i t).r RSP) = t.vector ∧
    ∀ j < 2, (install s i t).m.mem (BootTraceSample.physical i + 8*j) =
      s.m.mem (BootTraceSample.physical i + 8*j) := by
  have keep (a) (below : a < frame i) (ne : a ≠ current) :
      (install s i t).m.mem a = s.m.mem a := by
    simp only [install,ite_eq_right ne]
    repeat' split
    all_goals first | rfl | omega
  have small : current < token i ∧ token i + 32 < frame i ∧
      current < BootTraceSample.physical i ∧ BootTraceSample.physical i + 16 < frame i := by
    cases i <;> decide
  have vector : (install s i t).m.mem ((install s i t).r RSP) = t.vector := by
    have ne : frame i + 120 ≠ current := by omega
    change (install s i t).m.mem (frame i+120) = _
    simp [install,ne]
  refine ⟨⟨⟨c.stackPage,c.jobs,c.resultPage⟩,rfl,?_,?_,?_,?_⟩,?_,vector,?_⟩
  · change (install s i t).m.mem (frame i + 120 + 24) = _
    have ne : frame i + 120 + 24 ≠ current := by omega
    simp [install,ne]
  · simp [install]
  · exact (keep _ (by omega) (by omega)).trans c.root
  · exact (keep _ (by omega) (by omega)).trans c.other
  · unfold BootTraceSample.Metadata
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact c.metadata
  · intro j hj; exact keep _ (by omega) (by omega)

theorem delivered {b uart i x y z n} (ok : ServiceCapstone.check b = some uart)
    (exit : Exit.check b) (start : Call.Start b (jobId i) x)
    (shim : Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12)
    (path : XSteps Invoke.program 0 y Low.Wrapper.exitPC z n)
    (kernel : XSt) (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat)
    (ctx : ContextAt b i (supervisor kernel (Exit.publish (exec1 .ret z)))) :
    let s := supervisor kernel (Exit.publish (exec1 .ret z))
    ∃ r irq, BootTSS.resumeAt b (token i) = some r ∧
      BootIDT.invoke b 129 true s i (BootTSS.setStack r u) gf = some irq ∧
      Incoming irq i ∧ decision irq i = false ∧
      ∀ ra, BootTraceSample.sample irq ra =
        Receipt.exitFrame (BootReportHistory.address i) (answer b (jobId i)) := by
  intro s
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  have selected := BootTSS.selected cert i
  let r := BootTSS.planned b i
  let user := BootTSS.setStack r u
  let t := BootGate.trap .exit user gf
  have hit := BootIDT.delivers cert .exit s i user gf
  rw [BootGate.run_correct cert (show user.cs = 0x23 from cs)
    (BootTSS.stack cert selected u).1] at hit
  obtain ⟨incoming,metaOK,vec,keep⟩ := installed_exit ctx t
  change (install s i t).m.mem ((install s i t).r RSP) = 129 at vec
  have pub : Published b i (install s i t) := by
    refine ⟨x,y,z,n,start,shim,path,vec,?_⟩
    intro j hj
    have eq : BootTraceSample.physical i = Placement.dataPA (jobId i) := by cases i <;> rfl
    rw [← eq]; exact keep j hj
  refine ⟨r,install s i t,selected,hit,incoming,?_,fun ra => (sample_exit ok exit incoming metaOK pub ra).1⟩
  simp [BootInterrupt.decision,vec,BootInterrupt.keep]

end FormLang.Architecture.ServiceExitGate
