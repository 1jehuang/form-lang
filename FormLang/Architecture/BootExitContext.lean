import FormLang.Architecture.ServiceExitGate

/-! A post-yield image witness for either job. User and supervisor caches are
explicit views, not a claim that boot or a hardware cache switch ran. -/
namespace FormLang.Architecture.BootExitContext
open Backend.X64 Guest BootPair BootInterrupt ServiceHandoff ServiceCertificate ServiceExitGate
open Sys.KBootPages (Tenant root jobCR3)
open BootCacheWalk (byteImageMem)

/-- Use the physical word oracle everywhere, including unaligned addresses. -/
def user (b : Image) (i : Bool) : XSt :=
  let x := Call.warm b (jobId i) (byteImageMem b)
  {x with m := {x.m with mem := byteImageMem b}}

private theorem rebase {b t x} (s : Call.Start b t x) (m : Nat → Nat) (eq : m = byteImageMem b) :
    Call.Start b t {x with m := {x.m with mem := m}} := by
  refine ⟨⟨?_,?_,s.ready.fit,s.ready.df,?_⟩,?_,?_,s.ptr,s.rsp⟩
  · simpa only [Low.Hit,X86.pcid,X86.allowed] using s.ready.hit
  · simpa only [Shim.Writable,X86.pcid,X86.allowed] using s.ready.stack
  · intro j _
    change m (Placement.dataPA t + 8*j) = _
    rw [eq]
    unfold byteImageMem Sys.KBootPages.entry
    apply congrArg (fun off => Sys.KBootPages.le b off 8)
    cases t <;> simp only [Placement.dataPA,root] <;> omega
  · simpa only [Low.Wrapper.StackHit,X86.pcid,X86.allowed] using s.stack
  · simpa only [Exit.Writable,X86.pcid,X86.allowed] using s.write

theorem start (b i) : Call.Start b (jobId i) (user b i) :=
  rebase (Call.warm_start b (jobId i) (byteImageMem b)) _ rfl

/-- Reuse the image-prepared supervisor identity hits under the selected root.
Both admitted roots have PCID zero and the same low supervisor identity leaf. -/
def kernel (b : Image) (i : Bool) : XSt :=
  let x := BootImageEntry.prepare b
  {x with m := {x.m with cr3 := jobCR3 b (jobId i)}}

private theorem prepared_root (b : Image) : (BootImageEntry.prepare b).m.cr3 = jobCR3 b .a := by
  have frame (as : List Nat) (s : X86.MSt) :
      (as.foldl (fun m a => BootCacheLive.translated m a true) s).cr3 = s.cr3 := by
    induction as generalizing s with
    | nil => rfl
    | cons a as ih => rw [List.foldl_cons,ih]; rfl
  unfold BootImageEntry.prepare
  simp only [frame]; rfl

private theorem transfer {x : XSt} {i} (h : Context x i) (v : XSt) (cr : Nat)
    (pc : cr % 4096 = X86.pcid x.m) :
    Context (supervisor {x with m := {x.m with cr3 := cr}} v) i := by
  have lift {a w} (hit : Dispatch.Low.Hit x.m a w) :
      Dispatch.Low.Hit (supervisor {x with m := {x.m with cr3 := cr}} v).m a w := by
    obtain ⟨lo,f,look,d,allowed,pa⟩ := hit
    refine ⟨lo,f,?_,d,allowed,pa⟩
    change X86.look x.m.tlb (cr % 4096) _ = _
    rw [pc]; exact look
  exact ⟨fun w => lift (h.stackPage w),fun j w => lift (h.jobs j w),fun w => lift (h.resultPage w)⟩

private theorem context {b} (cert : PairedImage.accept b) (i : Bool) (v : XSt) :
    Context (supervisor (kernel b i) v) i := by
  have pages := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pages
  have pc : jobCR3 b (jobId i) % 4096 = X86.pcid (BootImageEntry.prepare b).m := by
    unfold X86.pcid
    rw [prepared_root]
    rw [pages.2 _ (by cases i <;> simp [jobId,Sys.KBootQuota.job]), pages.2 .a (by simp)]
    simp
  obtain ⟨_,tr,st⟩ := BootImageEntry.admitted cert
  have dest := (BootImageEntry.metadata cert).2.2
  exact transfer (x := BootImageEntry.prepare b) (i := i)
    ⟨st i,tr.slots,fun | false => dest | true => tr.dest⟩ v _ pc

private theorem read_slice (b : Image) (off pos n : Nat)
    (h : pos+n ≤ (b.extract off (off+16)).size) :
    Sys.KBootPages.le b (off+pos) n = Sys.KBootPages.le (b.extract off (off+16)) pos n := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    have bound : pos < (b.extract off (off+16)).size := by omega
    rw [Sys.KBootPages.le,Sys.KBootPages.le,getElem?_pos (b.extract off (off+16)) pos bound,
      getElem?_pos b (off+pos) (ByteArray.getElem_extract_aux bound),ByteArray.getElem_extract,
      Nat.add_assoc off pos,ih _ (by omega)]

private theorem metadata {b} (cert : Receipt.accept b) (i : Bool) :
    (byteImageMem b (token i + 24),BitVec.ofNat 64 (byteImageMem b (token i + 32))) =
      Receipt.job b (BootTraceSample.offset i) := by
  have words (off : Nat) (slice : Image) (size : slice.size = 16)
      (eq : b.extract off (off+16) = slice) :
      (Sys.KBootPages.le b off 8,BitVec.ofNat 64 (Sys.KBootPages.le b (off+8) 8)) =
      (Sys.KBootPages.le slice 0 8,BitVec.ofNat 64 (Sys.KBootPages.le slice 8 8)) := by
    subst slice
    exact Prod.ext (read_slice b off 0 8 (by omega))
      (congrArg (BitVec.ofNat 64) (read_slice b off 8 8 (by omega)))
  cases i
  · refine Eq.trans (words 0xa018 ⟨#[0,112,16,0,0,0,0,0,0,16,32,0,0,0,0,0]⟩ rfl ?_) (Receipt.jobs cert).1.symm
    exact Receipt.linked cert (off := 0xa018) (bs := [0,112,16,0,0,0,0,0,0,16,32,0,0,0,0,0]) (by
      unfold Receipt.spans; iterate 10 apply List.Mem.tail
      exact .head _)
  · refine Eq.trans (words 0x14018 ⟨#[0,16,17,0,0,0,0,0,0,32,32,0,0,0,0,0]⟩ rfl ?_) (Receipt.jobs cert).2.symm
    exact Receipt.linked cert (off := 0x14018) (bs := [0,16,17,0,0,0,0,0,0,32,32,0,0,0,0,0]) (by
      unfold Receipt.spans; iterate 11 apply List.Mem.tail
      exact .head _)

private theorem unique {code pc x q y z n} (r : Shim.Run code pc x q y n)
    (s : Shim.Run code pc x q z n) : y = z := by
  induction r generalizing z with
  | done => cases s; rfl
  | cons f e _ ih =>
    cases s with
    | cons f' e' tail =>
      rw [f] at f'; cases f'
      rw [e] at e'; cases e'
      exact ih tail

open Low.Wrapper Placement in
/-- Frame rule for the job record, beyond the peer-page guarantee of `Call.complete`. -/
private theorem record {b i x y z n} (valid : ServiceCertificate.accept b)
    (bytes : Shim.check b) (s : Call.Start b (jobId i) x)
    (stage : Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12)
    (path : XSteps Invoke.program 0 y exitPC z n) (d : Nat) :
    (Exit.publish (exec1 .ret z)).m.mem (token i + d) = x.m.mem (token i + d) := by
  have h := inputs valid (jobId i)
  obtain ⟨y',run,p⟩ := Shim.stage h bytes s.ready s.ptr s.rsp
  obtain rfl := unique run stage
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
  have sep : dataPA (jobId i)+8 < token i ∧ Shim.slotPA (jobId i) < token i ∧
      stackPA (jobId i) top < token i := by cases i <;> decide
  have outside : Outside (jobId i) (token i+d) := Or.inr (by omega)
  have ne : token i+d ≠ Shim.slotPA (jobId i) := by omega
  exact ((Exit.output (x := exec1 .ret z') wr ptr).2.2 _ (by omega) (by omega)).trans
    ((r.outside _ outside).trans (by rw [p.store,X86.upd,ite_eq_right ne]))

private theorem from_record {b i} (valid : ServiceCertificate.accept b) (v : XSt)
    (same : ∀ d, v.m.mem (token i+d) = byteImageMem b (token i+d)) :
    ContextAt b i (supervisor (kernel b i) v) := by
  obtain ⟨cert,receipt⟩ := gate valid
  refine ⟨context cert i v,?_,?_,?_⟩
  · change v.m.mem (token i+8) = jobCR3 b (jobId i)
    rw [same]; cases i <;> rfl
  · change v.m.mem (token i+16) = token (!i)
    rw [same]
    have peer := (PairedImage.initialization cert (fun _ => 0)).2 i
    cases i <;> exact peer
  · change (v.m.mem (token i+24),BitVec.ofNat 64 (v.m.mem (token i+32))) = _
    rw [same,same]; exact metadata receipt i

/-- Either admitted job reaches a publication with the supervisor context
required for `ServiceExitGate.delivered`, without assuming any exit-state facts. -/
theorem complete {b uart} (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (i : Bool) :
    ∃ y z n, Shim.Run (Shim.region b) 0x200002 (user b i) 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      ContextAt b i (supervisor (kernel b i) (Exit.publish (exec1 .ret z))) := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  obtain ⟨y,z,n,stage,path,_,bound,_⟩ := Call.complete (inputs valid _) (start b i) shim exit
  refine ⟨y,z,n,stage,path,bound,from_record valid _ ?_⟩
  intro d
  rw [record valid shim (start b i) stage path d]
  rfl

/-- The remaining trap inputs are explicit. No assumption on the incoming IRQ,
its sampled words or the supervisor translation context is needed. -/
theorem delivered {b uart} (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (i : Bool) (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (gf : Nat → Nat) :
    ∃ y z n, Shim.Run (Shim.region b) 0x200002 (user b i) 0x200050 y 12 ∧
      XSteps Invoke.program 0 y Low.Wrapper.exitPC z n ∧
      n + 1 ≤ 95 * (job b (jobId i)).code.length + 76 ∧
      let s := supervisor (kernel b i) (Exit.publish (exec1 .ret z))
      ∃ r irq, BootTSS.resumeAt b (token i) = some r ∧
        BootIDT.invoke b 129 true s i (BootTSS.setStack r u) gf = some irq ∧
        Incoming irq i ∧ decision irq i = false ∧
        ∀ ra, BootTraceSample.sample irq ra =
          Receipt.exitFrame (BootReportHistory.address i) (answer b (jobId i)) := by
  obtain ⟨y,z,n,stage,path,bound,ctx⟩ := complete ok exit i
  exact ⟨y,z,n,stage,path,bound,ServiceExitGate.delivered ok exit (start b i) stage path
    (kernel b i) u cs gf ctx⟩

end FormLang.Architecture.BootExitContext
