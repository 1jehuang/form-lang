import FormLang.Architecture.ServiceStart

/-! Two linked yields with an identity trace hook. B's supervisor uses the
prepared cache projection, but all of its RAM comes from A's dispatch. The
final warm guest projection is still an image witness, not a cache switch. -/
namespace FormLang.Architecture.ServiceResume
open Backend.X64 Guest BootInterrupt BootPair BootCallSite ServiceHandoff ServiceStart
open Sys.X86Trap (St cpl)
open BootRestore (Retained view)

def silent : Hook :=
  ⟨id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
   fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩

def peer (b : ByteArray) (z : XSt) :=
  ServiceExitGate.supervisor (BootExitContext.kernel b true) (reload service z)

private theorem invoke {b i u} (cert : PairedImage.accept b) (h : Initial i u)
    (s : XSt) (gf : Nat → Nat) :
    BootIDT.invoke b 128 true s i (BootTSS.setStack (BootTSS.planned b i) (afterInt u)) gf =
      some (install s i (BootGate.trap .yield (afterInt u) gf)) :=
  (BootIDT.delivers cert .yield s i _ gf).trans
    (BootGate.run_correct (u := BootTSS.setStack (BootTSS.planned b i) (afterInt u))
      cert h.cs (BootTSS.stack cert (BootTSS.selected cert i) (afterInt u)).1 s .yield gf)

/-- A live dispatch republishes its own token. Its other RAM effects are limited
to the result and wrapper stack, including CALL, RET and reload. -/
theorem published {i y z} (ready : Ready y i true)
    (path : XSteps Dispatch.program 0 (issue service y) 24 z 22) :
    (reload service z).m.mem (8*slot i) = token i ∧
    ∀ p, (p < BootWrapped.stack i - 48 ∨ BootWrapped.stack i + 8 ≤ p) →
      p ≠ 8*slot i → p ≠ 8*result → (reload service z).m.mem p = y.m.mem p := by
  obtain ⟨args,en,sv,_,mem,read⟩ := BootCallSite.prepare ready
  have sp := (issued ready).2.1
  generalize issue service y = s at args en sv mem read sp path
  obtain ⟨v,run,stop,_,_,_,_,out,hits⟩ := Dispatch.Low.wrapped en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop path run
  have cur : s.r 7 = slot i := args.1
  have val : s.r 2 = token i := args.2.2.1
  have dest : s.r 1 = result := args.2.2.2
  rw [BootRestore.reload_memory (c := service) (z := z) (hits _ _ read)]
  constructor
  · rw [out _ (by unfold Dispatch.Low.Outside; rw [sp]; cases i <;> decide),Dispatch.Low.writes,cur,dest,val]
    simp only [X86.upd,ite_eq_right (show 8*slot i ≠ 8*result by cases i <;> decide),ite_true]
  · intro p away job res
    rw [out _ (by unfold Dispatch.Low.Outside; rw [sp]; exact away),Dispatch.Low.writes,cur,dest,mem]
    simp only [X86.upd,ite_eq_right res,ite_eq_right job,
      ite_eq_right (show p ≠ BootWrapped.stack i by omega)]

private theorem untouched (s : XSt) (i : Bool) (t : Trap) (p : Nat)
    (ne : p ≠ current) (outside : p < frame i ∨ frame i+168 < p) :
    (install s i t).m.mem p = s.m.mem p := by
  have sep (n) (hn : n ≤ 48) : p ≠ frame i + 120 + n := by omega
  simp only [install,ite_eq_right ne,ite_eq_right (show p ≠ frame i+120 from sep 0 (by decide)),
    ite_eq_right (sep 8 (by decide)),ite_eq_right (sep 16 (by decide)),
    ite_eq_right (sep 24 (by decide)),ite_eq_right (sep 32 (by decide)),
    ite_eq_right (sep 40 (by decide)),ite_eq_right (sep 48 (by decide))]

private theorem suffix {b u gf x} (cert : PairedImage.accept b) (h : Initial false u)
    (call : BootIDT.invoke b 128 true (kernel b) false
      (BootTSS.setStack (BootTSS.planned b false) (afterInt u)) gf = some x)
    (inc : Incoming x false) :
    x.m.mem (x.r RSP) = 128 ∧ ∀ d, (save x).m.mem (token true+d) =
      BootCacheWalk.byteImageMem b (token true+d) := by
  have eq := Option.some.inj (call.symm.trans (invoke cert h (kernel b) gf))
  constructor
  · rw [eq]; rfl
  intro d
  have bounds : current < frame false ∧ frame false + 168 < token true := by decide
  have field := (save_correct inc).fields (token true+d-(frame false+120))
  rw [inc.sp,show frame false+120+(token true+d-(frame false+120)) = token true+d by omega] at field
  rw [field,eq]
  rw [untouched _ _ _ _ (by omega) (by omega)]; rfl

private theorem preserved {i x y z retire} (inc : Incoming x i)
    (irq : x.m.mem (x.r RSP) = 128) (live : decision x i = true)
    (handled : handler silent retire x = some y)
    (path : XSteps Dispatch.program 0 (issue service y) 24 z 22) :
    y = classify ((save x).set 3 ((save x).m.mem current)) ∧
    y.m.mem = (save x).m.mem ∧ Ready y i true ∧ Retained false (save x) (reload service z) := by
  obtain ⟨w,hw,ready,_⟩ := to_call inc silent retire
  rw [handled] at hw; cases hw
  rw [live] at ready
  obtain ⟨eq,mem⟩ := yield_memory inc irq live handled
  change y.m.mem = ((save x).set 3 ((save x).m.mem current)).m.mem at mem
  rw [set_mem] at mem
  refine ⟨eq,mem,ready,?_⟩
  intro k hk
  rw [BootRestore.dispatch_retains ready path false k hk,mem]

private theorem choice (s : XSt) (t : Trap) :
    decision (install s true t) true =
    keep t.vector (s.m.mem (token true+40)) (valid t.ss t.sp t.ip) := by
  have off : frame true = 0x116f50 := by decide
  simp [BootInterrupt.decision,install,XSt.r,X86.upd,current,off,token]

private theorem second {b s v} (cert : PairedImage.accept b) (h : Initial true v)
    (ctx : ServiceExitGate.ContextAt b true s)
    (slotA : s.m.mem (8*slot false) = token false) (gf : Nat → Nat) :
    ∃ x, BootIDT.invoke b 128 true s true
      (BootTSS.setStack (BootTSS.planned b true) (afterInt v)) gf = some x ∧
      Incoming x true ∧ decision x true = true ∧ x.m.mem (x.r RSP) = 128 ∧
      x.m.mem (8*slot false) = token false ∧ Retained false s (save x) := by
  let t := BootGate.trap .yield (afterInt v) gf
  obtain ⟨inc,_,irq,_⟩ := ServiceExitGate.installed_exit ctx t
  refine ⟨install s true t,invoke cert h s gf,inc,?_,irq,?_,?_⟩
  · rw [choice]
    change keep 128 (s.m.mem (token true+40))
      (BootInterrupt.valid v.ss (8*v.rsp) (v.rip+2)) = true
    rw [h.pc,h.ss,h.sp]; rfl
  · exact (untouched s true t (8*slot false) (by decide) (by decide)).trans slotA
  · have before : Retained false s (install s true t) := by
      intro k hk
      have bounds : current < frame false ∧ frame false + 168 < frame true := by decide
      exact untouched s true t (frame false+8*k) (by omega) (by omega)
    generalize install s true t = x at inc before ⊢
    have after := BootRestore.peer_save_retains inc
    simp only [Bool.not_true] at after
    exact fun k hk => (after k hk).trans (before k hk)

/-- Both yields take the live, non-retiring path. The second gate takes its
RAM from the first reload, and the final IRET consumes the second reload. -/
structure Roundtrip (b : ByteArray) (scratch : St) (gf : Nat → Nat) (retire : Hook)
    (u : St) (x y z : XSt) (v : St) (x' y' z' : XSt) (w : St) : Prop where
  launch : BootTSS.launch b = some (BootTSS.planned b false)
  initial : BootRestore.execute b (view (kernel b) false scratch) = some u
  initA : Initial false u
  fetchA : Shim.fetch (Shim.region b) u.rip = some (.int 128,2)
  invokeA : BootIDT.invoke b 128 true (kernel b) false
    (BootTSS.setStack (BootTSS.planned b false) (afterInt u)) gf = some x
  entryA : Incoming x false
  liveA : decision x false = true
  handlerA : handler silent retire x = some y
  bypassA : y = classify ((save x).set 3 ((save x).m.mem current))
  pathA : XSteps Dispatch.program 0 (issue service y) 24 z 22
  selectB : (reload service z).r 0 = token true
  branchB : nextPC service z = service.resumePC
  planB : BootTSS.resumeAt b ((reload service z).r 0) = some (BootTSS.planned b true)
  runB : BootRestore.execute b (view (reload service z) true scratch) = some v
  initB : Initial true v
  fetchB : Shim.fetch (Shim.region b) v.rip = some (.int 128,2)
  invokeB : BootIDT.invoke b 128 true (peer b z) true
    (BootTSS.setStack (BootTSS.planned b true) (afterInt v)) gf = some x'
  entryB : Incoming x' true
  liveB : decision x' true = true
  slotA : x'.m.mem (8*slot false) = token false
  handlerB : handler silent retire x' = some y'
  bypassB : y' = classify ((save x').set 3 ((save x').m.mem current))
  pathB : XSteps Dispatch.program 0 (issue service y') 24 z' 22
  selectA : (reload service z').r 0 = token false
  branchA : nextPC service z' = service.resumePC
  planA : BootTSS.resumeAt b ((reload service z').r 0) = some (BootTSS.planned b false)
  retained : Retained false (save x) (reload service z')
  runA : BootRestore.execute b (view (reload service z') false scratch) = some w
  rip : w.rip = 0x200002
  user : cpl w = 3
  same : Shim.resume (BootExitContext.user b false) w = BootExitContext.user b false
  start : Call.Start b (jobId false) (Shim.resume (BootExitContext.user b false) w)

theorem roundtrip {b uart} (ok : ServiceCapstone.check b = some uart)
    (frames : ∀ i, frameCheck b i) (scratch : St) (gf : Nat → Nat) (retire : Hook) :
    ∃ u x y z v x' y' z' w, Roundtrip b scratch gf retire u x y z v x' y' z' w := by
  have valid := (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1
  have cert := (ServiceCertificate.gate valid).1
  obtain ⟨launch,u,x,y,z,v,initial,initA,fetchA,invokeA,inc,live,handled,path,out,pc,planB,
    runB,initB,fetchB⟩ := ServiceStart.first ok frames scratch gf silent retire (fun _ _ _ => rfl)
  obtain ⟨irq,high⟩ := suffix cert initA invokeA inc
  obtain ⟨bypass,mem,ready,first⟩ := preserved inc irq live handled path
  obtain ⟨slotA,rest⟩ := published ready path
  have record (d : Nat) : (reload service z).m.mem (token true+d) = (save x).m.mem (token true+d) := by
    have bounds : BootWrapped.stack false + 8 ≤ token true ∧ 8*slot false < token true ∧
        8*result < token true := by decide
    rw [rest _ (by omega) (by omega) (by omega),mem]
  have ctx : ServiceExitGate.ContextAt b true (peer b z) :=
    BootExitContext.from_record (v := reload service z) valid (fun d => (record d).trans (high d))
  obtain ⟨x',invokeB,inc',live',irq',slot',middle⟩ := second cert initB ctx slotA gf
  obtain ⟨y',z',handled',path',_,out',pc'⟩ := BootInterrupt.dispatch cert inc' silent retire
  simp only [Bool.not_true,slot',BootDispatch.pick,Dispatch.ticks,
    ite_eq_right (show token false ≠ 0 by decide)] at path' out' pc'
  obtain ⟨bypass',_,_,last⟩ := preserved inc' irq' live' handled' path'
  have hold : Retained false (save x) (reload service z') := by
    intro k hk
    exact (last k hk).trans ((middle k hk).trans (first k hk))
  obtain ⟨w,runA,rip,user,same,start⟩ := afterYield cert initA invokeA inc hold scratch
  refine ⟨u,x,y,z,v,x',y',z',w,launch,initial,initA,fetchA,invokeA,inc,live,handled,bypass,
    path,out,pc,planB,runB,initB,fetchB,invokeB,inc',live',slot',handled',bypass',path',out',pc',
    ?_,hold,runA,rip,user,same,start⟩
  rw [out']; exact BootTSS.selected cert false

end FormLang.Architecture.ServiceResume
