import FormLang.Architecture.ServiceLoader
import FormLang.Architecture.ServicePlatformGate

/-! SERVICE from actual PT_LOAD RAM. `ServiceLoaded.Entries` fixes the first
supervisor to a global ELF word oracle. Instead, supply the prepared supervisor
cache at each yield with the *entire* preceding word map. Only the input and
record words, and the two initial frames, need agree with the oracle. As in
ServiceLoaded, setup, cache changes, instruction fetch and console operation
are projections, not a continuous hardware boot. -/
namespace FormLang.Architecture.ServiceLoaderTrace
open Backend.X64 Guest BootInterrupt BootPair BootCallSite ServiceStart ServiceRun
open ServiceExitGate ServiceHandoff BootSerialReturn
open BootRestore (Retained view)
open Sys.X86Trap (St cpl)
open Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy

variable {b : ByteArray} {i : Bool} {s x y z : XSt} {u : St}

private theorem rebase {k v : XSt} (c : ContextAt b i (supervisor k v))
    (field : ∀ d ∈ [8,16,24,32], s.m.mem (token i+d) = v.m.mem (token i+d)) :
    ContextAt b i (supervisor k s) := by
  refine ⟨⟨c.stackPage,c.jobs,c.resultPage⟩,(field 8 (by decide)).trans c.root,
    (field 16 (by decide)).trans c.other,?_⟩
  simp only [BootTraceSample.Metadata,ServiceExitGate.supervisor,field 24 (by decide),field 32 (by decide)]
  exact c.metadata

private theorem contextAt (cert : ServiceCertificate.accept b) (s : XSt)
    (ready : ServiceEntry.Ready b s.m.mem) (i : Bool) :
    ContextAt b i (supervisor (BootExitContext.kernel b i) s) :=
  rebase (BootExitContext.from_record (i := i) cert (BootExitContext.user b i) (fun _ => rfl))
    (ready.record i)

/-- Reservation words, quota limit and ledger window carried through launch. -/
def QuotaKey (a : Nat) :=
  a = 0x101000 ∨ a = 0x101008 ∨ a = 0x4001e0 ∨ (0x600200 ≤ a ∧ a < 0x600270)

private def Away (i : Bool) (p : Nat) :=
  (p ≠ 8*result ∧ p ≠ current) ∧ p ≠ 8*slot i ∧ (p < BootWrapped.stack i - 48 ∨ frame i + 168 < p)

private theorem quotaAway (i : Bool) (a : Nat) (key : QuotaKey a) : Away i a := by
  have bounds : 0x101008 < 8*slot i ∧ 8*slot i < 0x4001e0 ∧
      0x101008 < BootWrapped.stack i - 48 ∧ frame i + 168 < 0x4001e0 := by
    cases i <;> decide
  unfold QuotaKey at key
  unfold Away result current
  omega

private theorem savedOutside (inc : Incoming x i) (p : Nat) (away : Away i p) :
    (save x).m.mem p = x.m.mem p := by
  have sp : (cld x).r RSP = frame i + 120 := inc.sp
  have hits (k) (hk : k < regs.length) :
      Dispatch.Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    rw [show frame i + 120 - 8*(k+1) = frame i + (120-8*(k+1)) by omega]
    exact (operand_hits inc).2.2 true _ (by omega)
  obtain ⟨_,_,rest,_⟩ := Dispatch.Low.pushes regs (cld x) (by decide)
    (by rw [sp]; change 120 ≤ _; omega) hits
  apply rest
  rw [sp,show 8*regs.length = 120 by rfl]
  unfold Away BootInterrupt.frame at away; unfold BootInterrupt.frame; omega

private theorem outside (s : XSt) (t : Trap) (p : Nat) (away : Away i p) :
    (install s i t).m.mem p = s.m.mem p := by
  unfold Away BootInterrupt.frame at away
  have ne (d) (hd : d ≤ 48) : p ≠ frame i + 120 + d := by unfold BootInterrupt.frame; omega
  simp only [install,ite_eq_right (show p ≠ current by omega),
    ite_eq_right (show p ≠ frame i + 120 from ne 0 (by decide)),ite_eq_right (ne 8 (by decide)),
    ite_eq_right (ne 16 (by decide)),ite_eq_right (ne 24 (by decide)),ite_eq_right (ne 32 (by decide)),
    ite_eq_right (ne 40 (by decide)),ite_eq_right (ne 48 (by decide))]

private theorem transport (ready : ServiceEntry.Ready b s.m.mem)
    (same : ∀ p, Away i p → z.m.mem p = s.m.mem p)
    (pub : z.m.mem (8*slot i) = token i) : ServiceEntry.Ready b z.m.mem := by
  have low : current < 8*result := by decide
  have job : 8*slot i = token i := by cases i <;> decide
  constructor
  · intro j k hk
    refine (same _ ?_).trans (ready.data j k hk)
    let a := Placement.dataPA (jobId j)
    have bounds : 8*result < a ∧ (a + 2064 < token i ∨ token i < a) ∧
        (a + 2064 < BootWrapped.stack i - 48 ∨ frame i + 168 < a) := by
      unfold a; cases i <;> cases j <;> decide
    change Away i (a + 8*k); unfold Away; omega
  · intro j d hd
    refine (same _ ?_).trans (ready.record j d hd)
    have bounds : 8*result < token j ∧ (token j + 32 < token i ∨ token i ≤ token j) ∧
        (token j + 32 < BootWrapped.stack i - 48 ∨ frame i + 168 < token j) := by
      cases i <;> cases j <;> decide
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    unfold Away; omega
  · cases i
    · exact (same _ (by unfold Away; decide)).trans ready.live
    · exact pub

/-- One initial INT 128 and the linked live dispatch. The peer frame survives
and the yielding job's saved frame is available for a later restore. -/
structure Yield (b : ByteArray) (i : Bool) (s : XSt) (u : St) (gf : Nat → Nat)
    (retire : Hook) (x y z : XSt) (code : ByteArray := b) : Prop where
  invoke : BootIDT.invoke code 128 true (supervisor (BootExitContext.kernel b i) s) i
    (BootTSS.setStack (BootTSS.planned b i) (afterInt u)) gf = some x
  entry : Incoming x i
  live : decision x i = true
  handled : handler ServiceResume.silent retire x = some y
  bypass : y = classify ((save x).set 3 ((save x).m.mem current))
  path : XSteps Dispatch.program 0 (issue service y) 24 z 22
  selected : (reload service z).r 0 = token (!i)
  branch : nextPC service z = service.resumePC
  plan : BootTSS.resumeAt code ((reload service z).r 0) = some (BootTSS.planned b (!i))
  published : (reload service z).m.mem (8*slot i) = token i
  peer : Retained (!i) s (reload service z)
  own : Retained i (save x) (reload service z)
  ready : ServiceEntry.Ready b (reload service z).m.mem
  quota : ∀ a, QuotaKey a → (reload service z).m.mem a = s.m.mem a

private theorem choose (s : XSt) (h : Initial i u) (gf : Nat → Nat) :
    decision (install s i (BootGate.trap .yield (afterInt u) gf)) i = true := by
  have choice (t : Trap) : decision (install s i t) i =
      keep t.vector (s.m.mem (token i+40)) (valid t.ss t.sp t.ip) := by
    cases i <;> simp [BootInterrupt.decision,install,XSt.r,X86.upd,current,
      show frame false = 0x10cf50 by decide,show frame true = 0x116f50 by decide,token]
  rw [choice]
  change keep 128 _ (valid u.ss (8*u.rsp) (u.rip+2)) = true
  rw [h.pc,h.ss,h.sp]; rfl

private theorem bypassed {retire : Hook} (inc : Incoming x i) (irq : x.m.mem (x.r RSP) = 128)
    (live : decision x i = true) (handled : handler ServiceResume.silent retire x = some y) :
    y = classify ((save x).set 3 ((save x).m.mem current)) ∧ y.m.mem = (save x).m.mem := by
  obtain ⟨eq,mem⟩ := yield_memory inc irq live handled
  change y.m.mem = ((save x).set 3 ((save x).m.mem current)).m.mem at mem
  rw [set_mem] at mem
  exact ⟨eq,mem⟩

private theorem effects {retire : Hook} (ready : ServiceEntry.Ready b s.m.mem)
    (inc : Incoming x i) (irq : x.m.mem (x.r RSP) = 128) (live : decision x i = true)
    (handled : handler ServiceResume.silent retire x = some y)
    (path : XSteps Dispatch.program 0 (issue service y) 24 z 22)
    (gate : ∀ p, Away i p → x.m.mem p = s.m.mem p) :
    y = classify ((save x).set 3 ((save x).m.mem current)) ∧
    (reload service z).m.mem (8*slot i) = token i ∧ Retained (!i) s (reload service z) ∧
    Retained i (save x) (reload service z) ∧ ServiceEntry.Ready b (reload service z).m.mem ∧
    ∀ a, QuotaKey a → (reload service z).m.mem a = s.m.mem a := by
  obtain ⟨a,ha,r,_⟩ := to_call inc ServiceResume.silent retire
  rw [handled] at ha; cases ha
  rw [live] at r
  obtain ⟨pub,rest⟩ := ServiceResume.published r path
  obtain ⟨bypass,mem⟩ := bypassed inc irq live handled
  have same (p : Nat) (away : Away i p) : (reload service z).m.mem p = s.m.mem p := by
    have dist := away.2.2
    unfold BootInterrupt.frame at dist
    rw [rest p (by omega) away.2.1 away.1.1,mem,savedOutside inc p away]
    exact gate p away
  refine ⟨bypass,pub,?_,?_,transport ready same pub,fun a key => same a (quotaAway i a key)⟩
  · intro j hj
    apply same
    have low : current < 8*result := by decide
    have bounds : 8*result < frame (!i) ∧ (frame (!i)+168 < 8*slot i ∨ 8*slot i < frame (!i)) ∧
        (frame (!i)+168 < BootWrapped.stack i - 48 ∨ frame i + 168 < frame (!i)) := by
      cases i <;> decide
    unfold Away; omega
  · intro j hj
    rw [BootRestore.dispatch_retains r path i j hj,mem]

private theorem dispatchYield (cert : ServiceCertificate.accept b) (h : Initial i u)
    (ready : ServiceEntry.Ready b s.m.mem) (slotPeer : s.m.mem (8*slot (!i)) = token (!i))
    (gf : Nat → Nat) (retire : Hook) : ∃ x y z, Yield b i s u gf retire x y z := by
  have paired := (ServiceCertificate.gate cert).1
  let k := supervisor (BootExitContext.kernel b i) s
  let t := BootGate.trap .yield (afterInt u) gf
  let x := install k i t
  obtain ⟨inc,_,irq,_⟩ := installed_exit (contextAt cert s ready i) t
  have live : decision x i = true := choose k h gf
  have slotX : x.m.mem (8*slot (!i)) = token (!i) :=
    (outside (i := i) k t _ (by cases i <;> unfold Away <;> decide)).trans slotPeer
  obtain ⟨y,z,handled,path,_,sel,pc⟩ := BootInterrupt.dispatch paired (show Incoming x i from inc)
    ServiceResume.silent retire
  have nz : token (!i) ≠ 0 := by cases i <;> decide
  simp only [slotX,BootDispatch.pick,Dispatch.ticks,ite_eq_right nz] at path sel pc
  obtain ⟨bypass,pub,peer,own,next,quota⟩ := effects ready (x := x) inc irq live handled path
    (fun p away => outside k t p away)
  refine ⟨x,y,z,?_,inc,live,handled,bypass,path,sel,pc,?_,pub,peer,own,next,quota⟩
  · exact (BootIDT.delivers paired .yield k i _ gf).trans
      (BootGate.run_correct (u := BootTSS.setStack (BootTSS.planned b i) (afterInt u))
        paired h.cs (BootTSS.stack paired (BootTSS.selected paired i) (afterInt u)).1 k .yield gf)
  · rw [sel]; exact BootTSS.selected paired _

open ServiceLoader BootByteWalk

private theorem initialReady (cert : ServiceCertificate.accept b) (ram : Bytes) :
    ServiceEntry.Ready b (state b ram).m.mem := by
  obtain ⟨paired,ok⟩ := ServiceCertificate.gate cert
  have wordAt (p : Nat) (lo : 0x101000 ≤ p) (hi : p+8 ≤ 0x117000) :
      (state b ram).m.mem p = BootCacheWalk.byteImageMem b p := cold ok ram p lo hi
  constructor
  · intro j k hk
    have range : 0x101000 ≤ Placement.dataPA (jobId j) ∧
        Placement.dataPA (jobId j)+2072 ≤ 0x117000 := by cases j <;> decide
    exact wordAt _ (by omega) (by omega)
  · intro j d hd
    have range : 0x101000 ≤ token j ∧ token j+40 ≤ 0x117000 := by cases j <;> decide
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    exact wordAt _ (by omega) (by omega)
  · rw [wordAt _ (by decide) (by decide)]
    exact (PairedImage.initialization paired (fun _ => 0)).1 true

variable {B : Nat} {lsr : Nat → Nat} {uart : Receipt.Bytes}

/-- Suffix from the first dispatch's actual return state through both guest
entries. The abbreviation keeps the original Entries introduction and
elimination patterns unchanged. -/
abbrev Continuation (p : Pair b B lsr) (scratch : St) (gf : Nat → Nat) (retire : Hook)
    (code : ByteArray) (z : XSt) (v : St) (x' y' z' : XSt) (w r : St) :=
    BootRestore.execute code (view (reload service z) true scratch) = some v ∧ Initial true v ∧
    Shim.fetch (Shim.region code) v.rip = some (.int 128,2) ∧
    Yield b true (reload service z) v gf retire x' y' z' code ∧
    BootRestore.execute code (view (reload service z') false scratch) = some w ∧
    w.rip = 0x200002 ∧ cpl w = 3 ∧
    p.a.guest.x = Shim.resume (firstUser b (reload service z').m.mem) w ∧
    p.a.guest.x.m.mem = (reload service z').m.mem ∧
    BootRestore.execute code (view p.a.out true scratch) = some r ∧
    r.rip = 0x200002 ∧ cpl r = 3 ∧
    p.d.guest.x = Shim.resume (BootSecondEntry.user b p.a.out.m.mem) r

/-- Restore first from `start` (by default the PT_LOAD output), then from A's
reload. The two post-yield restores also use their actual predecessors. -/
def Entries (p : Pair b B lsr) (ram : Bytes) (scratch : St) (gf : Nat → Nat) (retire : Hook)
    (code : ByteArray := b) (start : XSt := ServiceLoader.state b ram) :=
  BootTSS.launch code = some (BootTSS.planned b false) ∧
  block (load b ram) 0x10035c 39 = PairedImage.restoreBytes.data.toList ∧
  ∃ u x y z v x' y' z' w r,
    BootRestore.execute code (view start false scratch) = some u ∧ Initial false u ∧
    Shim.fetch (block (load b ram) 0x200000 80) u.rip = some (.int 128,2) ∧
    Yield b false start u gf retire x y z code ∧
    Continuation p scratch gf retire code z v x' y' z' w r

/-- Both initial yields preserve the quota words of the actual launch state. -/
theorem Entries.quota {b B lsr} {p : Pair b B lsr} {ram scratch gf retire start}
    (e : Entries p ram scratch gf retire b start)
    (a : Nat) (key : QuotaKey a) : p.a.guest.x.m.mem a = start.m.mem a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_,_,_,second,_,_,_,_,mem,_⟩ := e
  rw [mem]
  exact (second.quota a key).trans (first.quota a key)

/-- Change only the code snapshot, retaining the pair and every trace witness. -/
theorem recode {m : ByteArray} (hm : PairedImage.accept m = true) (hb : PairedImage.accept b = true)
    (roots : ∀ t, Sys.KBootPages.jobCR3 m t = Sys.KBootPages.jobCR3 b t)
    (shim : Shim.region m = Shim.region b) {p : Pair b B lsr} {ram : Bytes} {scratch : St}
    {gf : Nat → Nat} {retire : Hook} {start : XSt} (e : Entries p ram scratch gf retire b start) :
    Entries p ram scratch gf retire m start := by
  have step {i s u x y z} (h : Yield b i s u gf retire x y z) :
      Yield b i s u gf retire x y z m := by
    refine ⟨?_,h.entry,h.live,h.handled,h.bypass,h.path,h.selected,h.branch,?_,
      h.published,h.peer,h.own,h.ready,h.quota⟩
    · exact (ServicePlatformGate.invoke hm hb .yield true _ i _ gf).trans h.invoke
    · rw [h.selected]; exact ServicePlatformGate.resume hm roots _
  obtain ⟨_,text,u,x,y,z,v,x',y',z',w,r,runA,initA,fetchA,a,runB,initB,fetchB,d,
    postA,pc,priv,user,mem,postB,rest⟩ := e
  have run := ServicePlatformGate.restore hm hb
  refine ⟨ServicePlatformGate.launch hm roots,text,u,x,y,z,v,x',y',z',w,r,
    (run _).trans runA,initA,fetchA,step a,(run _).trans runB,initB,?_,step d,
    (run _).trans postA,pc,priv,user,mem,(run _).trans postB,rest⟩
  rw [shim]; exact fetchB

private theorem linked (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (checks : ∀ i, frameCheck b i) {ram : Bytes} {start : XSt}
    (ready : ServiceEntry.Ready b start.m.mem) (keep : ∀ i, Retained i (state b ram) start)
    (scratch : St) (gf : Nat → Nat) (retire : Hook) (w : Within B lsr) :
    ∃ p : Pair b B lsr, Entries p ram scratch gf retire b start ∧
      p.a.guest.gf = gf ∧ p.d.guest.gf = gf := by
  obtain ⟨cert,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  obtain ⟨paired,receipt⟩ := ServiceCertificate.gate cert
  have loaded (i) : Retained i (BootExitContext.user b i) start :=
    fun j hj => (keep i j hj).trans (ServiceLoader.retained receipt ram i j hj)
  obtain ⟨u,initial,initA⟩ := ServiceStart.restore cert (checks false) (loaded false) scratch
  obtain ⟨text,guest⟩ := ServiceLoader.code receipt ram
  rw [PairedImage.restore_site paired] at text
  have fetch : Shim.fetch (block (load b ram) 0x200000 80) u.rip = some (.int 128,2) := by
    rw [guest,initA.pc]; exact (Shim.targets shim).1
  obtain ⟨x,y,z,a⟩ := dispatchYield cert initA ready ready.live gf retire
  have kept : Retained true (BootExitContext.user b true) (reload service z) :=
    fun j hj => (a.peer j hj).trans (loaded true j hj)
  obtain ⟨v,runB,initB⟩ := ServiceStart.restore cert (checks true) kept scratch
  obtain ⟨x',y',z',d⟩ := dispatchYield cert initB a.ready a.published gf retire
  have savedA : Retained false (save x) (reload service z') :=
    fun j hj => (d.peer j hj).trans (a.own j hj)
  obtain ⟨t,runA,pc,user,same,_⟩ := afterYield paired initA a.invoke a.entry savedA scratch
  obtain ⟨p,init,fa,fd,_⟩ := inheritRAM d.ready ok exit gf w
  have savedB : Retained true (save x') p.a.guest.x := by rw [init]; exact d.own
  obtain ⟨r,run,ip,priv,eq,_⟩ := ServicePeerRestore.resume ok p.a initB d.invoke d.entry savedB
    (successor ok p.a p.initial).2.2 scratch
  refine ⟨p,⟨BootTSS.launched paired,text,u,x,y,z,v,x',y',z',t,r,initial,initA,fetch,a,runB,initB,
    ?_,d,runA,pc,user,init.trans (ServicePeerRestore.inherit_ram same _).symm,?_,run,ip,priv,
    p.inherited.trans eq.symm⟩,fa,fd⟩
  · rw [initB.pc]; exact (Shim.targets shim).1
  · rw [init]; rfl

private theorem reads {s t n c} (h : BootSerialReturn.Run lsr c s t n) : t.reads ≤ s.reads+n := by
  induction h with
  | refl => simp
  | @step s t op len n _ _ ih =>
    have le : (BootSerialReturn.exec lsr op len s).reads ≤ s.reads+1 := by
      cases op <;> first | exact Nat.le_succ _ | exact Nat.le_refl _
    omega

private theorem limit (l : Lane b i B lsr) : l.t.reads ≤ rowBound B := by
  have h : l.t.reads ≤ 0+l.m := reads l.serial
  rw [Nat.zero_add] at h
  exact Nat.le_trans h l.bound

/-- The staged specialization of `ServiceLoaded.Result`, replacing its
oracle-based entries by the chained loader trace. Cost counts only the named
slices. The row and DONE reads share one bounded-ready UART stream. -/
structure Result (p : Pair staged B lsr) (ram : Bytes) (scratch : St)
    (gf : Nat → Nat) (retire : Hook) (start : XSt := ServiceLoader.state staged ram) : Prop where
  entries : Entries p ram scratch gf retire staged start
  flags : p.a.guest.gf = gf ∧ p.d.guest.gf = gf
  guarded : ServiceLoaded.Guarded p.a ∧ ServiceLoaded.Guarded p.d
  accounts : ∀ mem, ServiceAccounts.Checked p mem
  post : Outcome p wire
  observed : ∃ j, ServiceFinish.observe p = some (wire,33,j) ∧ j ≤ 2*rowBound B + 15*B
  decoded : Receipt.readPair wire = some (some 42,some 255)
  release : ServiceCertificate.released staged 33 wire = some (some 42,some 255)
  cost : p.counted + 44 ≤ 23019 + 2*rowBound B

private theorem guestBound (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (l : Lane b i B lsr) : l.guest.n + 1 ≤ 95 * (ServiceCertificate.job b (jobId i)).code.length + 76 := by
  obtain ⟨y,z,n,shim,path,bound,_⟩ := ServiceHandoff.reaches_exit ok exit i l.guest.x l.guest.start
  have eq := ServiceHandoff.deterministic shim l.guest.shim
  subst y
  obtain ⟨rfl,rfl⟩ := ret_det Low.Wrapper.terminal path l.guest.path
  exact bound

/-- Every linked voluntary pair with matching flags satisfies the staged contract. -/
theorem staged_result {p : Pair staged B lsr} {ram : Bytes} {scratch : St} {gf : Nat → Nat}
    {retire : Hook} {start : XSt} (w : Within B lsr) (entries : Entries p ram scratch gf retire staged start)
    (flags : p.a.guest.gf = gf ∧ p.d.guest.gf = gf) : Result p ram scratch gf retire start := by
  have post := outcome admission staged_exit p
  obtain ⟨j,out,le,decoded,release⟩ := ServiceFinish.result admission staged_exit w p
  refine ⟨entries,flags,⟨ServiceGuards.linked admission p.a,ServiceGuards.linked admission p.d⟩,
    ServiceAccounts.checked admission p,post,⟨j,out,?_⟩,?_,?_,?_⟩
  · have ha := limit p.a
    have hd := limit p.d
    omega
  · rw [decoded,staged_answers.1]
  · rw [release,staged_answers.1]
  · have ca := guestBound admission staged_exit p.a
    have cd := guestBound admission staged_exit p.d
    rw [show jobId false = .a by rfl] at ca
    rw [show jobId true = .b by rfl] at cd
    rw [lengths.1] at ca
    rw [lengths.2] at cd
    rw [Pair.counted,post.dispatchA,post.dispatchB]
    have ha := p.a.bound
    have hd := p.d.bound
    omega

/-- Start in ready supervisor RAM retaining both loaded frames. Code blocks
are still observed in the original PT_LOAD output. -/
theorem staged_from {ram : Bytes} {start : XSt} (ready : ServiceEntry.Ready staged start.m.mem)
    (keep : ∀ i, BootRestore.Retained i (ServiceLoader.state staged ram) start)
    (scratch : St) (gf : Nat → Nat) (retire : Hook) (w : Within B lsr) :
    ∃ p : Pair staged B lsr, Result p ram scratch gf retire start := by
  obtain ⟨p,entries,flags⟩ := linked admission staged_exit frames ready keep scratch gf retire w
  exact ⟨p,staged_result w entries flags⟩

/-- No successful restore, dispatch, schedule, receipt, or memory contents
are premises. Both initial yields are voluntary, without asynchronous events. -/
theorem staged_execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (retire : Hook)
    (w : Within B lsr) : ∃ p : Pair staged B lsr, Result p ram scratch gf retire := by
  obtain ⟨cert,_,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted admission).1
  exact staged_from (initialReady cert ram) (fun _ _ _ => rfl) scratch gf retire w

/-- Concrete inhabited UART and hook, still with arbitrary initial RAM. -/
theorem staged_ready (ram : Bytes) (scratch : St) (gf : Nat → Nat) :
    ∃ p : Pair staged 1 (fun _ => 0x20), Result p ram scratch gf ServiceResume.silent ∧
      p.counted + 44 ≤ 24855 := by
  obtain ⟨p,h⟩ := staged_execute ram scratch gf ServiceResume.silent within_ready
  exact ⟨p,h,h.cost⟩

end FormLang.Architecture.ServiceLoaderTrace
