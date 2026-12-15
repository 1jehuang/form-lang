import FormLang.Architecture.ServicePilotGuestDecode
import FormLang.Architecture.ServicePilotExitBridge

/-! Normal pilot retirement. The guest, not a separate trap witness, supplies
all saved registers, the byte stack, and the post-INT PC. RFLAGS is projected
to CF/ZF/DF and retained IF (no other flags are asserted). TSS readback
assumes stable descriptor and memory operations. This is the sequential
model with the explicit translation fills, successful interrupt delivery,
identity accesses, and balanced trace CALL of the component proofs. -/
namespace FormLang.Architecture.ServicePilotRetirement
open Backend.X64 Sys.KService Sys.KInvoke
open Sys.X86Trap (St)
open BootPair (token)
open ServicePilotGuestDecode (leave interrupt)
open ServicePilotExitBridge (Retired Terminal atEnd retire_warm)
open ServicePilotReset (suspended)
open Guest.Low.Wrapper (response)
open ServicePilotWitnessElf (pilot pilotView)

structure Checks (b : ByteArray) : Prop where
  image : ServicePilotOnly.check b
  task : ServicePilotRestore.taskCheck b
  code : ServicePilotCode.check b
  idt : ServicePilotIDT.check b
  handler : ServicePilotHandler.check b
  term : ServicePilotTerminal.check b
  reset : ServicePilotReset.check b
  back : ServicePilotReturn.check b

private theorem checked_slice (a e : Nat) (bytes : ByteArray)
    (h : Backend.X64ShippedAccept.sliceG pilotView.tree.get? a (e-a) == bytes.data.toList) :
    (pilot.extract a e == bytes) = true := by
  rw [pilotView.extract, beq_iff_eq.mp h]
  simp

/-- One fixed 206-byte comparison. Most time here is the five relocations
of the handler template, not an input-dependent execution or search. -/
private theorem pilot_handler : ServicePilotHandler.check pilot := by
  simp only [ServicePilotHandler.check, Bool.and_eq_true]
  refine ⟨⟨checked_slice _ _ _ ?_, checked_slice _ _ _ ?_⟩, checked_slice _ _ _ ?_⟩
  all_goals decide +kernel

theorem pilot_checks : Checks pilot := by
  obtain ⟨t,r,k⟩ := ServicePilotResetHits.pilot_checks
  refine ⟨ServicePilotWitnessElf.pilot_check, ?_, ServicePilotInvokeBytes.pilot_check,
    ?_, pilot_handler, t, r, k⟩
  all_goals
    simp only [ServicePilotRestore.taskCheck, ServicePilotIDT.check, Bool.and_eq_true]
    repeat' apply And.intro
    all_goals apply checked_slice; decide +kernel

variable {b : ByteArray} {q : Request} {x z : XSt} {n : Nat} {u : St}

/-- The actual resume code selects the TSS field used at delivery. -/
theorem Checks.resume (h : Checks b) :
    BootTSS.resumeAt b (token false) = some (BootTSS.planned b false) :=
  BootTSS.selected_of_sites (ServicePilotRestore.installed h.task) (ServicePilotOnly.resume h.image) false

/-- Unmodeled status bits are not implicit inputs to the guest result. -/
def flags (z : XSt) : Nat := 0x202 + z.cf.toNat + 64*z.zf.toNat + 1024*z.df.toNat

def snapshot (b : ByteArray) (mem : BootByteWalk.Bytes) (u : St) (z : XSt) (ip : Nat) : St :=
  BootTSS.fromBytes (BootTSS.writeStack mem 0x1010c0 (BootTSS.planned b false)) 0x1010c0
    {u with rip := ip, gpr := z.r, rsp := z.r RSP / 8, rflags := flags z}

/-- Decode the trap *at the translated RET destination*. No service step
on a missing stack translation or a non-INT destination. -/
def deliver (b : ByteArray) (mem : BootByteWalk.Bytes) (u : St) (z : XSt)
    (gf : Nat → Nat) : Option XSt :=
  match interrupt b z with
  | none => none
  | some (v,ip) => ServicePilotIDT.invoke b v true
      (ServicePilotContextB.sup (ServicePilotFetchResidue.primeAD false (leave z)))
      (snapshot b mem u (leave z) ip) gf

abbrev saved (b : ByteArray) (mem : BootByteWalk.Bytes) (u : St) (z : XSt) :=
  snapshot b mem u (leave z) 0x200007

abbrev callee (b : ByteArray) (mem : BootByteWalk.Bytes) (u : St) (z : XSt) (gf : Nat → Nat) :=
  atEnd (leave z) (saved b mem u z) gf

structure Context (x : XSt) : Prop where
  root : x.m.mem (token false+8) = x.m.cr3
  peer : x.m.mem (token false+16) = token true
  vector : x.m.mem 0x117000 = 129
  room : 0x117020+64 ≤ suspended x
  limit : suspended x+56 ≤ 0x11b020
  align : suspended x % 16 = 8

/-- Keep both the completed reset trace and the high-level result, so the
witness cannot silently exchange terminal states between the two proofs. -/
structure Returned (b : ByteArray) (q : Request) (x y z out : XSt) : Prop where
  reset : ∃ w, XSteps Scrub.reset 0 (ServicePilotReset.enter (ServicePilotResetHits.prime y))
    28 w 11283 ∧ fetchX Scrub.reset 28 = some .ret ∧
    ServicePilotReturn.finish b w = some (x.m.mem (suspended x + 48),out)
  post : ServicePilotReturn.Post y out
  sp : out.r RSP = suspended x + 56
  regs : ∀ k (hk : k < ServicePilotReturn.order.length),
    out.r ServicePilotReturn.order[k] = x.m.mem (suspended x + 8*k)
  result : out.r 0 = (leave z).r 0 ∧ out.r 2 = (leave z).r 2
  answer : response out = (engine q.input q.code).elim .invalid Response.result
  canonical : (out.r 0 = 0 ∧ out.r 2 = 0) ∨ (out.r 0 = 1 ∧ out.r 2 < 256)
  caller : ∀ a, suspended x ≤ a → out.m.mem a = x.m.mem a

structure Completed (b : ByteArray) (q : Request) (x z : XSt) (u : St)
    (mem : BootByteWalk.Bytes) (gf : Nat → Nat) (out : XSt) : Prop where
  delivered : deliver b mem u z gf = some (ServicePilotExitBridge.entry (leave z) (saved b mem u z) gf)
  retired : Retired b (leave z) (saved b mem u z) gf
  terminal : Terminal b (leave z) (saved b mem u z) gf
  stack : 8*(saved b mem u z).rsp = 0x205000
  returned : Returned b q x (callee b mem u z gf) z out

/-- Retirement needs only two token words and controller memory preserved,
not the guest's execution history or the remaining budget. -/
structure Endpoint (b : ByteArray) (q : Request) (x z : XSt) : Prop where
  int : interrupt b z = some (129,0x200007)
  ready : BootCacheWalk.Ready b .a (leave z).m
  stack : (leave z).r RSP = 0x205000
  cr3 : (leave z).m.cr3 = x.m.cr3
  root : (leave z).m.mem (token false+8) = x.m.mem (token false+8)
  peer : (leave z).m.mem (token false+16) = x.m.mem (token false+16)
  controller : ∀ a, 0x117000 ≤ a → (leave z).m.mem a = x.m.mem a
  answer : response (leave z) = (engine q.input q.code).elim .invalid Response.result
  canonical : ((leave z).r 0 = 0 ∧ (leave z).r 2 = 0) ∨
    ((leave z).r 0 = 1 ∧ (leave z).r 2 < 256)

private theorem finish (ok : Checks b) (c : Context x) (r : Endpoint b q x z)
    (mem : BootByteWalk.Bytes) (gf : Nat → Nat)
    (e : Terminal b (leave z) (saved b mem u z) gf) :
    ∃ out, Returned b q x (callee b mem u z gf) z out := by
  let y := callee b mem u z gf
  have ptr : suspended y = suspended x := e.suspended.trans (r.controller _ (by decide))
  have keep (a : Nat) (ha : suspended x ≤ a) : y.m.mem a = x.m.mem a := by
    have room := c.room
    have off : ServicePilotDeliveredAD.OffTables a := by
      intro t; cases t <;> simp only [ServicePilotDenied.TableByte,Sys.KBootPages.root] <;> omega
    exact (e.memory a off (by unfold BootInterrupt.current; omega) (by omega)).trans
      (r.controller a (by omega))
  obtain ⟨_,w,out,run,ret,done,p,caller⟩ := ServicePilotResetHits.terminal (x := y)
    ok.term ok.reset ok.back e.live e.psc e.cpl e.sp (by rw [ptr]; exact c.room)
    (by rw [ptr]; exact c.limit) (by rw [ptr]; exact c.align) e.allowed e.df
  rw [ptr, keep _ (by omega)] at done
  have a : out.r 0 = (leave z).r 0 := p.result.1.trans e.result.1
  have d : out.r 2 = (leave z).r 2 := p.result.2.trans e.result.2
  refine ⟨out,⟨w,run,ret,done⟩,p,?_,?_,⟨a,d⟩,?_,?_,?_⟩
  · rw [p.sp,ptr]
  · intro k hk; rw [p.regs k hk,ptr,keep _ (by omega)]
  · unfold response; rw [a,d]; exact r.answer
  · rw [a,d]; exact r.canonical
  · intro a ha; exact (caller a (by rw [ptr]; exact ha)).trans (keep a ha)

theorem at_endpoint (ok : Checks b) (c : Context x) (r : Endpoint b q x z)
    (cs : u.cs = 0x23) (mem : BootByteWalk.Bytes) (gf : Nat → Nat) :
    ∃ out, Completed b q x z u mem gf out := by
  have top : 8*(saved b mem u z).rsp0 = 0x10d000 := by
    rw [saved,snapshot,BootTSS.planned_readback]
    change 8 * ((token false + 16384) / 8) = 0x10d000
    decide
  have t := retire_warm (x := leave z) (u := saved b mem u z) ok.handler ok.idt r.ready
    (r.root.trans (c.root.trans r.cr3.symm))
    (r.peer.trans c.peer) ((r.controller _ (by decide)).trans c.vector)
    cs top gf
  have e := t.terminal ok.term
  obtain ⟨out,h⟩ := finish ok c r mem gf e
  refine ⟨out,?_,t,e,?_,h⟩
  · simp only [deliver, r.int]; exact t.invoke
  · change 8*((leave z).r RSP / 8) = _
    rw [r.stack]

/-- All continuation and result words are properties of the same execution.
No cold-cache, control-transfer target, or successful scan premise at exit. -/
theorem complete (ok : Checks b) (c : Context x) (r : ServicePilotGuestDecode.Run b q x z n)
    (cs : u.cs = 0x23) (mem : BootByteWalk.Bytes) (gf : Nat → Nat) :
    ∃ out, Completed b q x z u mem gf out :=
  at_endpoint ok c ⟨r.int, r.ready, r.stack, r.cr3, r.preserved _ (by decide),
    r.preserved _ (by decide), fun a ha => r.preserved a (by omega), r.answer, r.canonical⟩ cs mem gf

#print axioms pilot_checks
#print axioms at_endpoint
#print axioms complete

end FormLang.Architecture.ServicePilotRetirement
