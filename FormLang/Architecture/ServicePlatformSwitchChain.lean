import FormLang.Architecture.ServicePlatformVoluntarySafe
import FormLang.Architecture.ServicePlatformSwitchStart
import FormLang.Architecture.ServicePlatformSwitchActual
import FormLang.Architecture.ServicePlatformSwitchBudget
import FormLang.Architecture.ServicePlatformSwitchMap
import FormLang.Architecture.ServicePlatformSwitchReturnFrame
import FormLang.Architecture.ServicePlatformSwitchQuota

/-! Tie all four linked switch/IRET sequences to one accepted execution. -/
namespace FormLang.Architecture.ServicePlatformSwitchChain
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformFirstResume (Output)
open ServicePlatformFrontStep (start)
open ServicePlatformVoluntaryInput (cpu)
open ServicePlatformVoluntarySafe (Leg)
open ServicePlatformPaidTerminal (run)

variable {initial ram : Bytes} {x : XSt} {k : Nat} {lsr gf : Nat → Nat} {scratch : St}
  {s : Schedule} {last : Batch} {t : Tenant} {pad : ByteArray} {regs : Sys.KAdmission.Mem}
  {u : S} {rs : List ServiceDma.Reply} {f n g l i : Nat}

/-- No fresh launches or projected dispatch results: the four switch inputs
come from the accepted startup, two INT 128 handlers and A's INT 129 handler. -/
inductive Flow (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule)
    (last : Batch) (t : Tenant) (x : XSt) (f n g l i : Nat) (u : S)
    (rs : List ServiceDma.Reply) : Prop where
  | link {m : Bytes} {o q out b : Output} {e d a irq : Event} {y v ax bx z : XSt}
      {one two : S} {op len post opB lenB postB bytes ip w}
      (gate : ServicePlatformDma.returned ram s last = some (x,m,rs))
      (launch : ServicePlatformSwitchStart.Trace t x m scratch o)
      (first : Leg scratch gf false o e y q)
      (peer : ServicePlatformSwitchActual.Trace true y scratch q)
      (second : Leg scratch gf true q d v out)
      (resumed : ServicePlatformSwitchActual.Trace false v scratch out)
      (fetch : ServicePlatformRejoinFetch.fetch out = some (op,len,post))
      (finish : ServicePlatformExitRun.finish out op len post gf f = some (ax,a))
      (paidA : ServicePlatformPaidRun.accept lsr false a.ram
        (ServicePlatformExitGate.handler ax a) n = some one)
      (delayed : ServicePlatformSwitchActual.Trace true one.x scratch b)
      (fetchB : ServicePlatformRejoinFetch.fetch b = some (opB,lenB,postB))
      (shim : ServicePlatformShimStep.finishJob .b b opB lenB postB = some (z,bytes))
      (pub : ServicePlatformInvoke.finish g z bytes = some (ip,bx,w))
      (postIRQ : ServicePlatformExitRun.deliverAt true b.user bx ip w gf = some irq)
      (paidB : ServicePlatformPaidRun.accept (fun j => lsr (one.reads+j)) true irq.ram
        (ServicePlatformFinalGate.handler bx irq) l = some two)
      (done : ServicePlatformDoneStep.Path lsr
        (ServicePlatformDoneLive.start ⟨one,two,two.x,rs⟩) u i) :
      Flow ram scratch gf lsr s last t x f n g l i u rs

private theorem followed {job o e y out} (p : Leg scratch gf job o e y out) :
    ServicePlatformVoluntary.next job o scratch gf 80 = some out := by
  have a : ServicePlatformVoluntary.accept job o e 80 = some y := by
    simp [ServicePlatformVoluntary.accept,p.path,guard]
  simp only [ServicePlatformVoluntary.next,p.delivered,Option.bind_eq_bind,Option.bind_some,a,p.returned]

private theorem first {o m} (gate : ServicePlatformDma.returned ram s last = some (x,m,rs))
    (ok : ServicePlatformDma.execute ram scratch s last t = some (o,rs)) :
    ServicePlatformSwitchStart.Trace t x m scratch o := by
  simp only [ServicePlatformDma.execute,gate,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨b,path,rfl,_⟩ := ok
  exact ServicePlatformSwitchStart.trace path

private theorem flow {m o e y q d v out}
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs))
    (gate : ServicePlatformDma.returned ram s last = some (x,m,rs))
    (init : ServicePlatformDma.execute ram scratch s last t = some (o,rs))
    (one : Leg scratch gf false o e y q) (two : Leg scratch gf true q d v out) :
    Flow ram scratch gf lsr s last t x f n g l i u rs := by
  have launch := first gate init
  simp only [run,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨r,prior,z,stop,rfl,rfl⟩ := ok
  have done := (ServicePlatformSerialSuffix.sound stop).1
  simp only [ServicePlatformPaidRun.run,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at prior
  obtain ⟨⟨ax,a,ans⟩,initial,rowA,pa,⟨bx,irq⟩,again,rowB,pb,rfl⟩ := prior
  simp only [ServicePlatformVoluntaryDma.execute,init,Option.bind_eq_bind,Option.bind_some,
    followed one,followed two,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at initial
  obtain ⟨⟨op,len,mem⟩,fetch,⟨_,_⟩,posted,rfl,rfl,_⟩ := initial
  simp only [ServicePlatformPaidRun.again,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at again
  obtain ⟨b,back,⟨_,_,_⟩,fetchB,⟨_,_⟩,shim,⟨_,_,_⟩,pub,_,post,rfl,rfl⟩ := again
  exact .link gate launch one (ServicePlatformSwitchActual.trace one.returned)
    two (ServicePlatformSwitchActual.trace two.returned) fetch posted pa
    (ServicePlatformSwitchActual.trace back) fetchB shim pub post pb done

/-- Include the 30 startup switch instructions and three 28-step peer returns.
This subtotal excludes delivery, guest work and the path up to the launch RET. -/
theorem safe (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram pad regs x k)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    ServicePlatformPaidSafety.Safe ram lsr s last k f n g l i u rs ∧
    Flow ram scratch gf lsr s last t x f n g l i u rs ∧
    30+28+28+28+(80+80+n+l+i) = 27132+3*u.reads ∧
    27489 ≤ 30+28+28+28+(80+80+n+l+i) := by
  obtain ⟨p,price,lower,o,e,y,q,d,v,out,init,one,two⟩ := ServicePlatformVoluntarySafe.safe h launch ok
  refine ⟨p,?_,by omega,by omega⟩
  obtain ⟨_,_,_,_,_,_,_,st,_⟩ := ServicePlatformPaidTerminal.recover h
    ServiceModeSwitch.witness ServiceResume.silent ok regs
  obtain ⟨rfl,rfl⟩ := launch.unique (st.launch ram gf)
  have gate := (ServicePlatformDma.exact_return h st s last).trans (ite_eq_left p.length)
  rw [← p.replies] at gate
  exact flow ok gate init one two

#print axioms safe
end FormLang.Architecture.ServicePlatformSwitchChain
