import FormLang.Architecture.ServicePilotRetirement
import FormLang.Architecture.ServicePilotFrameMachine
import FormLang.Architecture.ServicePilotCallerFrame
import FormLang.Architecture.ServicePilotLoadedRequest

/-! A single normal call in the service pilot, from the supervisor ABI to
the return word supplied by that same caller. No paired-image admission,
prebuilt user stack, successful guest path, supplied interrupt registers,
cache hits, or reset success is assumed. The caller has already admitted the
request; owner, epoch, cancellation and accounting are not guest arguments.

This combines sequential projections: successful supervisor word accesses,
masked table words, a cold CR3 entry, explicit translation fills, stable TSS,
uninterrupted guest and successful INT delivery. It is not a continuous
hardware execution or a proof of the C controller or the serial protocol. -/
namespace FormLang.Architecture.ServicePilotNormal
open Backend.X64 Sys.KService Sys.KInvoke
open BootPair (token)
open BootByteWalk (Bytes)
open Sys.X86Trap (St)
open ServicePilotFrame (DeviceAt arena build Initial)
open ServicePilotEnter (request code guardPC)
open ServicePilotCallerFrame (Stack Saved before prologue publish)
open ServicePilotReset (suspended)
open ServicePilotFrameMachine (user Prepared Source)
open ServicePilotRetirement (Checks Completed callee)
open Guest.Low.Wrapper (response)
open ServicePilotWitnessElf (pilot)

structure Input (b : ByteArray) (q : Request) (x : XSt) : Prop where
  loaded : Source b x
  peer : x.m.mem (token false + 16) = token true
  vector : x.m.mem 0x117000 = 129
  stack : Stack x
  small : q.code.length ≤ 256
  arg : x.r 7 = q.input.toNat
  len : x.r 2 = q.code.length
  gas : x.r 1 = q.code.length
  source : x.r 2 = 0 ∨ ∃ base, DeviceAt base ∧ x.r 6 = arena base
  payload : ∀ j, j < q.code.length → x.m.mem (8*x.r 6 + 8*j) = loadCode q.code j

variable {b : ByteArray} {q : Request} {x z out : XSt} {u : St} {n : Nat}

abbrev guest (b : ByteArray) (x : XSt) (u : St) := user b (before x) (request x) u

theorem Input.pass (h : Input b q x) (ok : Checks b) :
    guardPC (code b) (x.r 7) (x.r 2) (x.r 1) = 0x100432 := by
  rw [ServicePilotEnter.guards (ServicePilotOnly.enter ok.image),h.arg,h.len,h.gas]
  exact ite_eq_left ⟨Nat.le_of_lt_succ q.input.toNat_lt,h.small,rfl⟩

theorem Input.ip (h : Input b q x) : ServicePilotFrame.entry (request x) = 0x200000 := by
  simp [ServicePilotFrame.entry,request,h.vector]

private theorem Input.small' (h : Input b q x) : (request x).count ≤ 256 :=
  show x.r 2 ≤ 256 by rw [h.len]; exact h.small

private theorem Input.tag (h : Input b q x) : (request x).tag ≤ 255 := by
  change x.r 7 ≤ 255
  rw [h.arg]; exact Nat.le_of_lt_succ q.input.toNat_lt

/-- Staging and restore consume precisely the words seen by the supervisor.
This includes the real order of publication, after the frame stores. -/
structure Started (b : ByteArray) (q : Request) (x : XSt) (scratch u : St) : Prop where
  guard : guardPC (code b) (x.r 7) (x.r 2) (x.r 1) = 0x100432
  saved : Saved x
  frame : build (before x) (request x) =
    publish (code b) (build (prologue (code b) x) (request x))
  copy : ∀ a, 0x107000 ≤ a → a < 0x109000 →
    (build (before x) (request x)).m.mem a =
      ServicePilotFrame.forward (before x).m.mem (x.r 6) (x.r 2) a
  selected : BootTSS.resumeAt b (token false) = some (BootTSS.planned b false)
  restore : BootRestore.execute b
    (BootRestore.view (build (before x) (request x)) false scratch) = some u
  initial : Initial (request x) u
  ip : u.rip = 0x200000
  job : (guest b x u).m.cr3 = Sys.KBootPages.jobCR3 b .a
  prepared : Prepared b (before x) (request x) u
  entry : ServicePilotGuestDecode.Entry b q (guest b x u)
  context : ServicePilotRetirement.Context (guest b x u)

private theorem ingress (h : Input b q x) (s : Saved x) (p : Prepared b (before x) (request x) u) :
    ServicePilotGuestDecode.Entry b q (guest b x u) := by
  refine ⟨p.ready,p.ht,p.hp,p.hk,p.sp,p.fit,h.small,p.arg.trans h.arg,p.ptr,
    p.len.trans h.len,p.gas.trans h.len,?_⟩
  intro j hj
  have lt : j < x.r 2 := h.len.symm ▸ hj
  have lo : 0x11b020 ≤ 8*x.r 6 + 8*j := by
    rcases h.source with zero | ⟨base,dev,addr⟩
    · omega
    · rw [addr]; exact (dev.bounds j (Nat.lt_of_lt_of_le hj h.small)).2.1
  exact (p.payload j lt).trans ((s.controller _ lo).trans (h.payload j hj))

private theorem ptr_eq {v y : XSt} (keep : ∀ a, 0x117000 ≤ a → v.m.mem a = y.m.mem a) :
    suspended v = suspended y := keep 0x117010 (by decide)

private theorem context (h : Input b q x) (s : Saved x) (p : Prepared b (before x) (request x) u) :
    ServicePilotRetirement.Context (guest b x u) := by
  have ptr : suspended (guest b x u) = suspended (before x) := ptr_eq p.controller
  exact ⟨p.root, p.peer.trans (s.peer.trans h.peer),
    (p.controller _ (by decide)).trans (s.vector.trans h.vector),
    by rw [ptr]; exact s.room, by rw [ptr]; exact s.limit, by rw [ptr]; exact s.align⟩

theorem Input.saved_source (h : Input b q x) (s : Saved x) : Source b (before x) := by
  refine h.loaded.transport ?_ (s.below _ (by decide) (by decide) (by decide))
  intro a cell
  have := ServicePilotTableRun.cell_range cell
  exact s.below a (by omega) (by omega) (by omega)

theorem start (ok : Checks b) (h : Input b q x) (scratch : St) :
    ∃ u, Started b q x scratch u := by
  have en := ServicePilotOnly.enter ok.image
  have s := ServicePilotCallerFrame.saves en h.stack
  have site : ServicePilotRestore.check b := Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (ServicePilotOnly.resume ok.image), beq_iff_eq.mpr (ServicePilotOnly.restore ok.image)⟩
  obtain ⟨u,restore,initial⟩ := ServicePilotRestore.returns site (before x) (request x) scratch
    (ServicePilotEnter.selected en x).2
  have p := ServicePilotFrameMachine.prepare_live ok.image (h.saved_source s) h.small' h.tag initial
  obtain ⟨v,_,_,root,same⟩ := ServicePilotFrameMachine.path_live ok.image (h.saved_source s) h.small' initial
  have job : (guest b x u).m.cr3 = Sys.KBootPages.jobCR3 b .a := (congrArg X86.MSt.cr3 same).trans root
  exact ⟨u,h.pass ok,s,ServicePilotCallerFrame.commute en x _ h.small' h.source,
    fun a lo hi => (ServicePilotFrame.staged _ _ h.small' h.source a lo hi).1,ok.resume,
    restore,initial,initial.ip.trans h.ip,job,p,ingress h s p,context h s p⟩

/-- Caller-visible postcondition, independently of the initial contents of
both private pages or any value beneath the caller's incoming RSP. -/
structure Result (q : Request) (x out : XSt) : Prop where
  sp : out.r RSP = x.r RSP + 8
  regs : ∀ k (hk : k < ServicePilotReturn.order.length),
    out.r ServicePilotReturn.order[k] = x.r ServicePilotReturn.order[k]
  above : ∀ a, x.r RSP ≤ a → out.m.mem a = x.m.mem a
  canonical : (out.r 0 = 0 ∧ out.r 2 = 0) ∨ (out.r 0 = 1 ∧ out.r 2 < 256)
  answer : response out = (engine q.input q.code).elim .invalid Response.result
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 → Scrub.Low.byte out a = 0
  frame : ∀ a, 0x10cf50 ≤ a → a < 0x10d000 → Scrub.Low.byte out a = 0
  dead : out.m.mem 0x109000 = 0

structure Execution (b : ByteArray) (q : Request) (x : XSt) (scratch : St)
    (mem : Bytes) (gf : Nat → Nat) (u : St) (z out : XSt) (n : Nat) : Prop where
  start : Started b q x scratch u
  run : ServicePilotGuestDecode.Run b q (guest b x u) z n
  exit : Completed b q (guest b x u) z u mem gf out
  target : ∃ w, XSteps Scrub.reset 0
    (ServicePilotReset.enter (ServicePilotResetHits.prime (callee b mem u z gf))) 28 w 11283 ∧
    ServicePilotReturn.finish b w = some (x.m.mem (x.r RSP),out)
  result : Result q x out
  cost : n + 3 ≤ 95*q.code.length + 78 ∧ n + 3 ≤ 24398

/-- The exit snapshot can follow a later IRET. It is the original caller
frame, not the last restore's scratch state, that determines the ABI. -/
theorem Started.finish {scratch mem gf v} (s : Started b q x scratch u)
    (c : Completed b q (guest b x u) z v mem gf out) :
    (∃ w, XSteps Scrub.reset 0
      (ServicePilotReset.enter (ServicePilotResetHits.prime (callee b mem v z gf))) 28 w 11283 ∧
      ServicePilotReturn.finish b w = some (x.m.mem (x.r RSP),out)) ∧ Result q x out := by
  have t := c.returned
  have ptr : suspended (guest b x u) = suspended (before x) := ptr_eq s.prepared.controller
  have saved := s.saved
  have room := saved.room
  have sp := saved.sp
  have keep (a : Nat) (ha : suspended (before x) ≤ a) :
      (guest b x u).m.mem a = (before x).m.mem a := by
    exact s.prepared.controller a (by omega)
  obtain ⟨w,run,_,done⟩ := t.reset
  rw [ptr,keep _ (by omega),saved.ra] at done
  refine ⟨⟨w,run,done⟩,⟨?_,?_,?_,t.canonical,t.answer,t.post.arena,
    t.post.frame,t.post.dead⟩⟩
  · rw [t.sp,ptr]; omega
  · intro k hk; rw [t.regs k hk,ptr,keep _ (by omega),saved.regs k hk]
  · intro a ha
    exact (t.caller a (by omega)).trans ((keep a (by omega)).trans (saved.above a ha))

/-- From an admitted supervisor call, without a supplied user path or
assumed return. The bound is for guest instructions, not elapsed time. -/
theorem execute (ok : Checks b) (h : Input b q x) (scratch : St) (mem : Bytes) (gf : Nat → Nat) :
    ∃ u z out n, Execution b q x scratch mem gf u z out n := by
  obtain ⟨u,s⟩ := start ok h scratch
  obtain ⟨z,n,r⟩ := ServicePilotGuestDecode.execute ok.code s.entry
  obtain ⟨out,c⟩ := ServicePilotRetirement.complete ok s.context r s.initial.cs mem gf
  obtain ⟨target,result⟩ := s.finish c
  refine ⟨u,z,out,n,s,r,c,target,result,r.bound,?_⟩
  have := r.bound; have := h.small; omega


/-- In particular the witnesses cannot hide nondeterministic substitutions
of an unrelated restore, result, reset completion or guest step count. -/
theorem Execution.unique {scratch v : St} {mem : Bytes} {gf : Nat → Nat} {z' out' m}
    (e : Execution b q x scratch mem gf u z out n)
    (d : Execution b q x scratch mem gf v z' out' m) :
    u = v ∧ z = z' ∧ out = out' ∧ n = m := by
  have same := Option.some.inj (e.start.restore.symm.trans d.start.restore)
  subst v
  obtain ⟨rfl,rfl⟩ := ret_det Guest.Low.Wrapper.terminal e.run.path d.run.path
  obtain ⟨w,p,f⟩ := e.target
  obtain ⟨w',p',f'⟩ := d.target
  have eq := (ret_det (show fetchX Scrub.reset 28 = some .ret by rfl) p p').1
  subst w'
  exact ⟨rfl,rfl,(Prod.mk.inj (Option.some.inj (f.symm.trans f'))).2,rfl⟩

open ServicePilotLoadedRequest (caller)
open ServicePilotIretFields (iretCheck iretOutcome gdt gdtLimit)

/-- The pilot descriptor checks apply to the *actual* restored values. -/
theorem Started.iret {scratch : St} (s : Started pilot q x scratch u) :
    let f : ServicePilotIretFields.Fields := ⟨u.rip,u.cs,u.rflags,8*u.rsp,u.ss⟩
    iretCheck gdt gdtLimit 0 f ∧ iretOutcome f = (3,1,0) := by
  dsimp only
  rw [s.ip,s.initial.cs,s.initial.flags,s.initial.stack,s.initial.ss]
  exact ServicePilotIretFields.iret_pilot _ (by decide)

private theorem ofCaller {dt sp ret : Nat}
    (a : ServicePilotLoadedRequest.Input x q dt sp ret)
    (dev : DeviceAt dt) (small : q.code.length ≤ 256)
    (lo : 0x117020+112 ≤ sp) (hi : sp+8 ≤ 0x11b020) (align : sp % 16 = 8) :
    Input pilot q x := by
  have stack : Stack x := ⟨by rw [a.sp]; omega, by rw [a.sp]; exact hi, by rw [a.sp]; exact align⟩
  exact ⟨.loaded a.loaded,a.peer,a.vector,stack,small,a.arg,a.len,a.gas,.inr ⟨dt,dev,a.ptr⟩,a.payload⟩

/-- Concrete non-vacuity for all bounded inputs. The only source of tables,
peer links and executable bytes is the actual loaded pilot. The caller and
TSS byte view are taken over the same load. The stipulated caller word is a
projected return *target*, not authority to execute at that address. -/
theorem loaded (ram : Bytes) (x : XSt) (q : Request) (dt sp ret : Nat)
    (dev : DeviceAt dt) (small : q.code.length ≤ 256) (lo : 0x117020+112 ≤ sp)
    (hi : sp+8 ≤ 0x11b020) (align : sp % 16 = 8) (scratch : St) (gf : Nat → Nat) :
    let c := caller ram x q dt sp ret
    let mem := ServicePilotLoadedRun.load pilot ram
    ∃ u z out n, Execution pilot q c scratch mem gf u z out n ∧
      out.r RSP = sp+8 ∧ (∀ a, 0x11b020 ≤ a → out.m.mem a = c.m.mem a) ∧
      ∃ w, XSteps Scrub.reset 0 (ServicePilotReset.enter
        (ServicePilotResetHits.prime (callee pilot mem u z gf))) 28 w 11283 ∧
        ServicePilotReturn.finish pilot w = some (ret,out) := by
  intro c mem
  have a := ServicePilotLoadedRequest.staged ram x q dt sp ret dev small lo hi
  obtain ⟨u,z,out,n,e⟩ := execute ServicePilotRetirement.pilot_checks
    (ofCaller a dev small lo hi align) scratch mem gf
  obtain ⟨w,p,f⟩ := e.target
  rw [a.sp,a.ra] at f
  exact ⟨u,z,out,n,e,e.result.sp.trans (congrArg (· + 8) a.sp),
    fun addr ha => e.result.above addr (by rw [a.sp]; omega),w,p,f⟩

#print axioms Started.finish
#print axioms execute
#print axioms Execution.unique
#print axioms Started.iret
#print axioms loaded

end FormLang.Architecture.ServicePilotNormal
