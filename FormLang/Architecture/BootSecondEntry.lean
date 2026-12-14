import FormLang.Architecture.ServiceRetirement

/-! Warm B entry on the physical word oracle left by A. Only B's input
words and four immutable job fields have to survive supervisor activity.
The user cache and registers are constructed, not a proof of a context switch. -/
namespace FormLang.Architecture.BootSecondEntry
open Backend.X64 Guest BootPair BootInterrupt ServiceHandoff ServiceCertificate ServiceExitGate
open ServiceRetirement
open BootCacheWalk (byteImageMem)

structure Ready (b : Image) (m : Nat → Nat) : Prop where
  data : ∀ j < 259, m (Placement.dataPA .b + 8*j) = byteImageMem b (Placement.dataPA .b + 8*j)
  record : ∀ d ∈ [8,16,24,32], m (token true+d) = byteImageMem b (token true+d)

variable {b : Image} {m : Nat → Nat} {uart : Receipt.Bytes}

/-- No overlay of even the aligned payload words. -/
def user (b : Image) (m : Nat → Nat) : XSt :=
  let x := BootExitContext.user b true
  {x with m := {x.m with mem := m}}

theorem Ready.transport {m' : Nat → Nat} (h : Ready b m)
    (data : ∀ j < 259, m' (Placement.dataPA .b + 8*j) = m (Placement.dataPA .b + 8*j))
    (record : ∀ d ∈ [8,16,24,32], m' (token true+d) = m (token true+d)) : Ready b m' :=
  ⟨fun j hj => (data j hj).trans (h.data j hj), fun d hd => (record d hd).trans (h.record d hd)⟩

theorem rebase {x t} (s : Call.Start b t x)
    (eq : ∀ j < 259, m (Placement.dataPA t + 8*j) = x.m.mem (Placement.dataPA t + 8*j)) :
    Call.Start b t {x with m := {x.m with mem := m}} := by
  refine ⟨⟨?_,?_,s.ready.fit,s.ready.df,?_⟩,?_,?_,s.ptr,s.rsp⟩
  · simpa only [Low.Hit,X86.pcid,X86.allowed] using s.ready.hit
  · simpa only [Shim.Writable,X86.pcid,X86.allowed] using s.ready.stack
  · intro j hj; exact (eq j hj).trans (s.ready.data j hj)
  · simpa only [Low.Wrapper.StackHit,X86.pcid,X86.allowed] using s.stack
  · simpa only [Exit.Writable,X86.pcid,X86.allowed] using s.write

theorem start (h : Ready b m) : Call.Start b (jobId true) (user b m) :=
  rebase (BootExitContext.start b true) h.data

private theorem switch {k v w : XSt} {i} (ctx : Context (supervisor k v) i) :
    Context (supervisor k w) i := by
  exact ⟨ctx.stackPage,ctx.jobs,ctx.resultPage⟩

open Low.Wrapper Placement in
/-- Frame rule for the job record, beyond the peer-page guarantee of `Call.complete`. -/
theorem outside_writes {b i x y z n} (valid : ServiceCertificate.accept b)
    (bytes : Shim.check b) (s : Call.Start b (jobId i) x)
    (stage : Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12)
    (path : XSteps Invoke.program 0 y exitPC z n) (addr : Nat) (away : Outside (jobId i) addr)
    (slot : addr ≠ Shim.slotPA (jobId i)) (data : addr ≠ dataPA (jobId i))
    (next : addr ≠ dataPA (jobId i)+8) :
    (Exit.publish (exec1 .ret z)).m.mem addr = x.m.mem addr := by
  have h := inputs valid (jobId i)
  obtain ⟨y',run,p⟩ := Shim.stage h bytes s.ready s.ptr s.rsp
  obtain rfl := ServiceHandoff.deterministic run stage
  have a := p.stable
  have stack : StackHit (jobId i) y'.m := by
    simpa only [StackHit,X86.pcid,X86.allowed,a.tlb,a.cr3,a.cpl,a.smap,a.ac,a.pkru] using s.stack
  have entry : Entry b (jobId i) (job b (jobId i)) y' :=
    ⟨p.entry.hit,stack,p.stack,p.direction,p.arg,p.ptr,p.len,p.gas,p.fit,p.entry.payload⟩
  obtain ⟨z',m,steps,r⟩ := execute h entry
  obtain ⟨rfl,rfl⟩ := ret_det terminal steps path
  have stable := p.stable.trans r.stable
  have wr : Exit.Writable (jobId i) z'.m := by
    simpa only [Exit.Writable,X86.pcid,X86.allowed,stable.tlb,stable.cr3,stable.cpl,
      stable.smap,stable.ac,stable.pkru] using s.write
  have ptr : (exec1 .ret z').r 12 = dataVA (jobId i) :=
    (r.restored 12 (by decide)).trans ((p.saved 12 (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans s.ptr)
  exact ((Exit.output (x := exec1 .ret z') wr ptr).2.2 _ data next).trans
    ((r.outside _ away).trans (by rw [p.store,X86.upd,ite_eq_right slot]))

open Low.Wrapper Placement in
theorem above_stack {b i x y z n} (valid : ServiceCertificate.accept b)
    (bytes : Shim.check b) (s : Call.Start b (jobId i) x)
    (stage : Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12)
    (path : XSteps Invoke.program 0 y exitPC z n) (addr : Nat) (high : token i ≤ addr) :
    (Exit.publish (exec1 .ret z)).m.mem addr = x.m.mem addr := by
  have sep : dataPA (jobId i)+8 < token i ∧ Shim.slotPA (jobId i) < token i ∧
      stackPA (jobId i) top < token i := by cases i <;> decide
  exact outside_writes valid bytes s stage path addr (.inr (by omega))
    (by omega) (by omega) (by omega)

/-- Transport the supervisor facts, not the memory, from the image witness. -/
theorem from_start {i : Bool} {x : XSt} (ok : ServiceCapstone.check b = some uart) (code : Exit.check b)
    (init : Call.Start b (jobId i) x)
    (record : ∀ d ∈ [8,16,24,32], x.m.mem (token i+d) = byteImageMem b (token i+d)) :
    ∃ y z n, Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      ContextAt b i (supervisor (BootExitContext.kernel b i) (Exit.publish (exec1 .ret z))) := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  obtain ⟨y,z,n,stage,path,_,bound,_⟩ := Call.complete (inputs valid _) init shim code
  obtain ⟨_,z₀,_,st₀,path₀,_,ctx⟩ := BootExitContext.complete ok code i
  let sup (v : XSt) := supervisor (BootExitContext.kernel b i) (Exit.publish (exec1 .ret v))
  have same (d : Nat) (hd : d ∈ [8,16,24,32]) :
      (sup z).m.mem (token i+d) = (sup z₀).m.mem (token i+d) :=
    (above_stack valid shim init stage path _ (Nat.le_add_right _ d)).trans
      ((record d hd).trans (above_stack valid shim (BootExitContext.start b i) st₀ path₀ _
        (Nat.le_add_right _ d)).symm)
  refine ⟨y,z,n,stage,path,bound,⟨switch ctx.toContext,(same 8 (by decide)).trans ctx.root,
    (same 16 (by decide)).trans ctx.other,?_⟩⟩
  · change BootTraceSample.Metadata (sup z) i b
    unfold BootTraceSample.Metadata
    rw [same 24 (by decide),same 32 (by decide)]
    exact ctx.metadata

theorem complete (ok : ServiceCapstone.check b = some uart) (code : Exit.check b) (h : Ready b m) :
    ∃ y z n, Shim.Run (Shim.region b) 0x200002 (user b m) 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId true)).code.length + 76 ∧
      ContextAt b true (supervisor (BootExitContext.kernel b true) (Exit.publish (exec1 .ret z))) :=
  from_start ok code (start h) h.record

theorem warm (ok : ServiceCapstone.check b = some uart) (code : Exit.check b) (h : Ready b m)
    (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat) :
    ∃ irq, ∃ e : ExitAt b true irq, e.x.m.mem = m ∧ RetAccess.Certified b (jobId true) e.z ∧
      BootInterrupt.Incoming irq true ∧ BootInterrupt.decision irq true = false ∧
      e.n + 1 ≤ 95 * (job b (jobId true)).code.length + 76 ∧
      ∀ ra, BootTraceSample.sample irq ra = Receipt.exitFrame (BootReportHistory.address true) (answer b (jobId true)) := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  obtain ⟨y,z,n,stage,path,bound,ctx⟩ := complete ok code h
  obtain ⟨t,w,sel,hit,incoming,off,frame⟩ := delivered ok code (start h)
    stage path (BootExitContext.kernel b true) u cs gf ctx
  rw [BootTSS.selected cert] at sel
  cases sel
  let e : ExitAt b true w := ⟨_,y,z,n,start h,stage,path,_,u,cs,gf,ctx,hit⟩
  have cr : e.x.m.cr3 = Sys.KBootPages.jobCR3 b (jobId true) := by
    have pages := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
    simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pages
    exact (pages.2 (jobId true) (by simp [jobId,Sys.KBootQuota.job])).symm
  exact ⟨w,e,rfl,e.ret ok cr,incoming,off,bound,frame⟩

/-- A's return, publication and actual INT 129 installation all leave B ready. -/
theorem afterA_ready {irq : XSt} (ok : ServiceCapstone.check b = some uart) (e : ExitAt b false irq)
    (initial : Ready b e.x.m.mem) : Ready b irq.m.mem := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (gate valid).1
  let s := supervisor e.kernel (Exit.publish (exec1 .ret e.z))
  let u := BootTSS.setStack (BootTSS.planned b false) e.user
  have hit := BootIDT.delivers cert .exit s false u e.gf
  rw [BootGate.run_correct cert (show u.cs = 0x23 from e.cs)
    (BootTSS.stack cert (BootTSS.selected cert false) e.user).1] at hit
  have eq : irq = install s false (BootGate.trap .exit u e.gf) :=
    Option.some.inj (e.entered.symm.trans hit)
  have keep (a : Nat) (high : Placement.dataPA .b ≤ a) : irq.m.mem a = e.x.m.mem a := by
    have sep : current < Placement.dataPA .b ∧ frame false + 168 < Placement.dataPA .b ∧
        token false ≤ Placement.dataPA .b := by decide
    have frameA := above_stack valid shim e.start e.shim e.path a (by omega)
    refine Eq.trans (b := s.m.mem a) ?_ frameA
    rw [eq]; simp only [install]
    repeat' split
    all_goals first | rfl | omega
  exact initial.transport (fun j _ => keep _ (Nat.le_add_right _ _)) (fun d _ => keep _
    (Nat.le_trans (show Placement.dataPA .b ≤ token true by decide) (Nat.le_add_right _ d)))

theorem afterA {irq : XSt} (ok : ServiceCapstone.check b = some uart) (e : ExitAt b false irq)
    (initial : e.x = BootExitContext.user b false) : Ready b irq.m.mem := by
  apply afterA_ready ok e
  rw [initial]
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end FormLang.Architecture.BootSecondEntry
