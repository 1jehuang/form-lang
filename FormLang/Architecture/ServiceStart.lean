import FormLang.Architecture.BootExitContext

/-! The initial SERVICE IRET frames and the first (yield) dispatch. The normal
service certificate already checks R12 and RSP. `frameCheck` pins the remaining
consumed ELF words, not the ignored vector/error slots. As in BootImageEntry,
assume the segment map, successful fetch and the supervisor cache preparation.
The restore and supervisor views here are separate projections of one image,
not a proof of a loader, cache switch or uninterrupted execution. -/
namespace FormLang.Architecture.ServiceStart
open Backend.X64 Guest BootInterrupt BootPair BootCallSite ServiceHandoff
open Sys.X86Trap (St cpl canonical)
open BootRestore (Retained view)

/-- Physical slot k in the initial frame, with the original byte-valued RSP. -/
def word (b : ByteArray) (i : Bool) (k : Nat) :=
  BootCacheWalk.byteImageMem b (frame i + 8*k)

def frameCheck (b : ByteArray) (i : Bool) : Bool :=
  ((List.range 15).all fun k => k == 3 || word b i k == 0) &&
    word b i 17 == 0x200000 && word b i 18 == 0x23 &&
    word b i 19 == 0x202 && word b i 21 == 0x1b

structure Initial (i : Bool) (u : St) : Prop where
  regs : ∀ r ∈ BootInterrupt.regs, u.gpr r = if r = 12 then Placement.dataVA (jobId i) else 0
  pc : u.rip = 0x200000
  cs : u.cs = 0x23
  flags : u.rflags = 0x202
  sp : 8*u.rsp = 0x205000
  ss : u.ss = 0x1b
  user : cpl u = 3

private theorem r12 : ∀ j : Fin 15, regs.getD j.val 0 = 12 ↔ 14-j.val = 3 := by decide +kernel

/-- Restore from any memory preserving the twenty consumed image words.
All fifteen registers come from POPs, independently of the scratch state. -/
theorem restore {b i z} (valid : ServiceCertificate.accept b) (check : frameCheck b i)
    (loaded : Retained i (BootExitContext.user b i) z) (scratch : St) :
    ∃ u, BootRestore.execute b (view z i scratch) = some u ∧ Initial i u := by
  have h := ServiceCertificate.inputs valid (jobId i)
  have layout := h.job
  simp only [Placement.layout,Bool.and_eq_true,beq_iff_eq] at layout
  have ptr : word b i 3 = Placement.dataVA (jobId i) := by cases i <;> exact layout.1.2
  have sp : word b i 20 = 0x205000 := by cases i <;> exact layout.2
  simp only [frameCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    beq_iff_eq] at check
  obtain ⟨⟨⟨⟨zero,ip⟩,cs⟩,flags⟩,ss⟩ := check
  let v := view z i scratch
  have read (k) (hk : k < 15 ∨ (17 ≤ k ∧ k < 22)) : v.mem (v.rsp+k) =
      if k = 20 then word b i k / 8 else word b i k := by
    have aligned : 8*(frame i / 8) = frame i := by cases i <;> decide
    simp only [v,view,Nat.add_left_cancel_iff,Nat.mul_add,aligned,loaded k hk]; rfl
  let g := fun r => if r = 12 then Placement.dataVA (jobId i) else 0
  have saved (j) (hj : j < regs.length) : v.mem (v.rsp+regs.length-1-j) = g (regs.getD j 0) := by
    have len : regs.length = 15 := rfl
    rw [show v.rsp+regs.length-1-j = v.rsp+(14-j) by omega,read _ (by omega),
      ite_eq_right (show 14-j ≠ 20 by omega)]
    unfold g
    simp only [show regs.getD j 0 = 12 ↔ 14-j = 3 from r12 ⟨j,hj⟩]
    split
    · rename_i eq; rw [eq,ptr]
    · rename_i ne; exact (zero _ (by omega)).resolve_left ne
  have rip : v.mem (v.rsp+17) = 0x200000 := (read 17 (by decide)).trans ip
  obtain ⟨u,path,gr,pc,c,f,s,t,priv,_⟩ := BootRestore.returns h.image v
    (by change Sys.X86Trap.KCS % 4 = 0; decide) g saved
    (by rw [rip]; exact Or.inl (by decide)) ((read 18 (by decide)).trans cs)
  refine ⟨u,path,gr,pc.trans rip,c,f.trans ((read 19 (by decide)).trans flags),?_,
    t.trans ((read 21 (by decide)).trans ss),priv⟩
  rw [s,read 20 (by decide),sp]; rfl

/-- The initial live-ins are exactly those of the warm guest witness, not
just equal modulo the word width. The projection supplies its own TLB. -/
theorem Initial.project {i u} (h : Initial i u) (b : ByteArray) :
    Shim.resume (BootExitContext.user b i) u = BootExitContext.user b i := by
  have member : ∀ r : Fin 16, r.val ≠ RSP → r.val ∈ BootInterrupt.regs := by decide +kernel
  have values : (BootExitContext.user b i).m.reg = fun r =>
      if r = 12 then Placement.dataVA (jobId i) else if r = RSP then 0x205000 else 0 := rfl
  have clear : (BootExitContext.user b i).df = false := rfl
  generalize BootExitContext.user b i = x at values clear ⊢
  have reg : (Shim.resume x u).m.reg = x.m.reg := by
    funext r
    by_cases sp : r = RSP
    · subst r; rw [values]; exact h.sp
    simp only [Shim.resume,ite_eq_right sp]
    split
    · rename_i lt
      rw [h.regs r (member ⟨r,lt⟩ sp)]
      simp only [values,ite_eq_right sp]
    · rfl
  have df : (Shim.resume x u).df = x.df := by simp only [Shim.resume,h.flags,clear]; rfl
  change Shim.resume x u = x
  change {x with m := {x.m with reg := (Shim.resume x u).m.reg}, df := (Shim.resume x u).df} = x
  rw [reg,df]

/-- Use the prepared supervisor cache with the loader's original RAM. -/
def kernel (b : ByteArray) := ServiceExitGate.supervisor (BootImageEntry.prepare b)
  (BootExitContext.user b false)

private theorem transfer {x : XSt} (ctx : Context x false) (y : XSt) :
    Context (ServiceExitGate.supervisor x y) false :=
  ⟨ctx.stackPage,ctx.jobs,ctx.resultPage⟩

private theorem ram (b : ByteArray) : (kernel b).m.mem = BootCacheWalk.byteImageMem b := rfl

private theorem context {b} (cert : PairedImage.accept b) : Context (kernel b) false := by
  obtain ⟨_,tr,st⟩ := BootImageEntry.admitted cert
  have read := (BootImageEntry.metadata cert).2.2
  exact transfer (x := BootImageEntry.prepare b)
    ⟨st false,tr.slots,fun | false => read | true => tr.dest⟩ (BootExitContext.user b false)

private theorem prepared (b : ByteArray) : (BootImageEntry.prepare b).m.cr3 = Sys.KBootPages.jobCR3 b .a := by
  have eq (as : List Nat) (s : X86.MSt) :
      (as.foldl (fun m a => BootCacheLive.translated m a true) s).cr3 = s.cr3 := by
    induction as generalizing s with
    | nil => rfl
    | cons a as ih => rw [List.foldl_cons,ih]; rfl
  unfold BootImageEntry.prepare
  simp only [eq]; rfl

/-- INT 80h saves the address *after* the two-byte instruction. -/
def afterInt (u : St) : St := {u with rip := u.rip + 2}

private theorem delivery {b u} (cert : PairedImage.accept b) (h : Initial false u) (gf : Nat → Nat) :
    ∃ x, BootIDT.invoke b 128 true (kernel b) false
      (BootTSS.setStack (BootTSS.planned b false) (afterInt u)) gf = some x ∧
      Incoming x false ∧ decision x false = true ∧ x.m.mem (x.r RSP) = 128 ∧
      x.m.mem (8*slot true) = token true ∧ Retained true (BootExitContext.user b true) x := by
  have init := PairedImage.initialization cert (fun _ => 0)
  let t := BootGate.trap .yield (afterInt u) gf
  have ctx := context cert
  have cr : (kernel b).m.mem (token false + 8) = (kernel b).m.cr3 := by
    have sup (x y : XSt) : (ServiceExitGate.supervisor x y).m.cr3 = x.m.cr3 := rfl
    rw [ram]
    simp only [kernel,sup,prepared]; rfl
  have mem := ram b
  generalize kernel b = s at ctx cr mem ⊢
  have peer : s.m.mem (token false+16) = token true := by rw [mem]; exact init.2 false
  have live : s.m.mem (8*slot true) = token true := by rw [mem]; exact init.1 true
  obtain ⟨inc,slots,choice⟩ := installed ctx cr peer t
  refine ⟨_,?_,inc,?_,rfl,(slots true).trans live,?_⟩
  · exact (BootIDT.delivers cert .yield _ _ _ _).trans
      (BootGate.run_correct (u := BootTSS.setStack (BootTSS.planned b false) (afterInt u))
        cert h.cs (BootTSS.stack cert (BootTSS.selected cert false) (afterInt u)).1 _ _ _)
  · rw [choice]; unfold t BootGate.trap afterInt
    simp only [h.sp,h.ss,h.pc]; rfl
  · intro k _
    have hi : frame false + 168 < frame true ∧ current < frame true := by decide
    simp only [install,ite_eq_right (show frame true+8*k ≠ current by omega),
      ite_eq_right (show frame true+8*k ≠ frame false+120 by omega),
      ite_eq_right (show frame true+8*k ≠ frame false+120+8 by omega),
      ite_eq_right (show frame true+8*k ≠ frame false+120+16 by omega),
      ite_eq_right (show frame true+8*k ≠ frame false+120+24 by omega),
      ite_eq_right (show frame true+8*k ≠ frame false+120+32 by omega),
      ite_eq_right (show frame true+8*k ≠ frame false+120+40 by omega),
      ite_eq_right (show frame true+8*k ≠ frame false+120+48 by omega)]
    rw [mem]; rfl

/-- Yield does not call the end-service hook. Only the trace hook needs a
frame rule, and only on the saved peer words. -/
theorem yield_memory {i} {x y : XSt} (entry : Incoming x i)
    (irq : x.m.mem (x.r RSP) = 128) (live : decision x i = true)
    {trace retire : Hook} (ok : handler trace retire x = some y) :
    let a := (save x).set 3 ((save x).m.mem current)
    y = classify (trace.run a) ∧ y.m.mem = (trace.run a).m.mem := by
  obtain ⟨cs,rsp,cr⟩ := guards ok
  have saved := save_correct entry
  have eq := (classify_saved saved trace).2.1
  unfold handler at ok
  generalize save x = s at ok saved eq rsp cr ⊢
  let a := s.set 3 (s.m.mem current)
  have vector : a.m.mem (a.r RSP+120) = 128 := by
    rw [show a.r RSP = frame i from saved.sp]; exact (saved.fields 0).trans irq
  have path : route a ≠ .timer := by rw [route,vector]; decide
  have sp : a.r RSP = a.r 3 + 0x3f50 := rsp
  have root : a.m.cr3 = a.m.mem (a.r 3+8) := cr
  unfold a at sp root path
  simp only [cs,sp,root,ite_eq_right path,beq_self_eq_true] at ok
  change some (finish retire (classify (trace.run a))) = some y at ok
  have choose : keep ((trace.run a).m.mem ((trace.run a).r RSP+120))
      ((trace.run a).m.mem ((trace.run a).r 3+40))
      (continuation (trace.run a).m.mem ((trace.run a).r RSP)) = true := by
    simp only [ite_eq_right path] at eq
    exact eq.trans live
  have job : (trace.run a).r 3 = token i := (trace.job a).trans saved.active
  have nz : (classify (trace.run a)).r 2 ≠ 0 := by
    simp only [classify,set_r,ite_true,choose]; rw [job]; cases i <;> decide
  have same := Option.some.inj ok
  rw [finish,ite_eq_right nz] at same
  subst y
  have vec : (trace.run a).m.mem ((trace.run a).r RSP+120) = 128 := by
    rw [trace.sp,trace.fields _ _ (by decide),vector]
  refine ⟨rfl,?_⟩
  simp only [classify,set_mem,charge,vec,ite_eq_right (show 128 ≠ 32 by decide)]
  rfl

private theorem compose {i x y z} (a : Retained i x y) (b : Retained i y z) : Retained i x z :=
  fun k hk => (b k hk).trans (a k hk)

/-- A launches from its original frame. Its first instruction yields to B.
The B frame used by the second IRET is read from *post-dispatch* memory.
`resumeAt` projects the setup on the image, not a dynamic CR3 write. -/
theorem first {b uart} (ok : ServiceCapstone.check b = some uart)
    (frames : ∀ i, frameCheck b i) (scratch : St) (gf : Nat → Nat) (trace retire : Hook)
    (safe : ∀ a, Retained true a (trace.run a)) :
    BootTSS.launch b = some (BootTSS.planned b false) ∧
    ∃ u x y z v, BootRestore.execute b (view (kernel b) false scratch) = some u ∧
      Initial false u ∧ Shim.fetch (Shim.region b) u.rip = some (.int 128,2) ∧
      BootIDT.invoke b 128 true (kernel b) false
        (BootTSS.setStack (BootTSS.planned b false) (afterInt u)) gf = some x ∧
      Incoming x false ∧ decision x false = true ∧ handler trace retire x = some y ∧
      XSteps Dispatch.program 0 (issue service y) 24 z 22 ∧
      (reload service z).r 0 = token true ∧ nextPC service z = service.resumePC ∧
      BootTSS.resumeAt b ((reload service z).r 0) = some (BootTSS.planned b true) ∧
      BootRestore.execute b (view (reload service z) true scratch) = some v ∧
      Initial true v ∧ Shim.fetch (Shim.region b) v.rip = some (.int 128,2) := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (ServiceCertificate.gate valid).1
  have loaded : Retained false (BootExitContext.user b false) (kernel b) := by
    intro k _; rw [ram]; rfl
  obtain ⟨u,run,h⟩ := restore valid (frames false) loaded scratch
  obtain ⟨x,invoke,inc,live,vec,peer,mem⟩ := delivery cert h gf
  obtain ⟨y,z,handled,path,_,out,pc⟩ := BootInterrupt.dispatch cert inc trace retire
  obtain ⟨w,hw,ready,_⟩ := to_call inc trace retire
  rw [handled] at hw; cases hw
  have savePeer := BootRestore.peer_save_retains inc
  have retained : Retained true (save x) y := by
    intro k hk
    have safeA := safe ((save x).set 3 ((save x).m.mem current)) k hk
    rw [set_mem] at safeA
    rw [(yield_memory inc vec live handled).2]
    exact safeA
  have post := BootRestore.dispatch_retains ready path true
  have loadedB : Retained true (BootExitContext.user b true) (reload service z) :=
    compose (compose (compose mem savePeer) retained) post
  obtain ⟨v,runB,hB⟩ := restore valid (frames true) loadedB scratch
  simp only [Bool.not_false,peer,BootDispatch.pick,Dispatch.ticks,
    ite_eq_right (show token true ≠ 0 by decide)] at path out pc
  refine ⟨BootTSS.launched cert,u,x,y,z,v,run,h,?_,invoke,inc,live,handled,path,out,pc,?_,runB,hB,?_⟩
  · rw [h.pc]; exact (Shim.targets shim).1
  · rw [out]; exact BootTSS.selected cert true
  · rw [hB.pc]; exact (Shim.targets shim).1

/-- Whenever the yielded job is scheduled again with its frame intact, the
linked restore actually returns to the first shim load. The resumed register
projection on the warm image is exactly the post-yield `Call.Start` witness.
This is not a proof that the peer eventually yields or that RAM is unchanged. -/
theorem afterYield {b i u s gf x z} (cert : PairedImage.accept b) (h : Initial i u)
    (invoke : BootIDT.invoke b 128 true s i
      (BootTSS.setStack (BootTSS.planned b i) (afterInt u)) gf = some x)
    (entry : Incoming x i) (hold : Retained i (save x) z) (scratch : St) :
    ∃ v, BootRestore.execute b (view z i scratch) = some v ∧ v.rip = 0x200002 ∧
      cpl v = 3 ∧ Shim.resume (BootExitContext.user b i) v = BootExitContext.user b i ∧
      Call.Start b (jobId i) (Shim.resume (BootExitContext.user b i) v) := by
  have path := (BootIDT.delivers cert .yield s i
    (BootTSS.setStack (BootTSS.planned b i) (afterInt u)) gf).trans
    (BootGate.run_correct (u := BootTSS.setStack (BootTSS.planned b i) (afterInt u))
      cert h.cs (BootTSS.stack cert (BootTSS.selected cert i) (afterInt u)).1 s .yield gf)
  have eq : x = install s i (BootGate.trap .yield (afterInt u) gf) :=
    Option.some.inj (invoke.symm.trans path)
  have fields : x.m.mem (x.r RSP+16) = 0x200002 ∧ x.m.mem (x.r RSP+32) = 0x202 ∧
      x.m.mem (x.r RSP+40) = 0x205000 ∧ x.m.mem (x.r RSP+48) = 0x1b := by
    have low : current < frame i := by cases i <;> decide
    rw [eq]
    simp [install,BootGate.trap,afterInt,XSt.r,X86.upd,h.pc,h.flags,h.sp,h.ss] <;> omega
  obtain ⟨ip,fl,sp,ss⟩ := fields
  obtain ⟨v,run,gr,rip,cs,f,t,q,user⟩ := BootRestore.delayed cert (save_correct entry)
    hold scratch (by rw [ip]; exact Or.inl (by decide)) entry.cs (by rw [sp])
  have init : Initial i {v with rip := 0x200000} := by
    refine ⟨?_,rfl,cs,f.trans fl,t.trans sp,q.trans ss,user⟩
    intro r hr
    have ne : r ≠ RSP := (by decide : ∀ j ∈ regs, j ≠ RSP) r hr
    have reg : x.r r = u.gpr r := by rw [eq]; exact ite_eq_right ne
    exact (gr r hr).trans (reg.trans (h.regs r hr))
  have same : Shim.resume (BootExitContext.user b i) v = BootExitContext.user b i := init.project b
  exact ⟨v,run,rip.trans ip,user,same,by rw [same]; exact BootExitContext.start b i⟩

end FormLang.Architecture.ServiceStart
