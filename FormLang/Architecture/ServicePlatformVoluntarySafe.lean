import FormLang.Architecture.ServicePlatformVoluntaryCharge
import FormLang.Architecture.ServicePlatformVoluntaryPreserve
import FormLang.Architecture.ServicePlatformVoluntaryTimeline

/-! Recover both silent voluntary interrupt paths on every accepted paid execution. -/
namespace FormLang.Architecture.ServicePlatformVoluntarySafe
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
open ServicePlatformVoluntaryRun (run)
open ServicePlatformVoluntary (Passed)
open ServicePlatformIntQuota (view)

variable {initial ram : Bytes} {x : XSt} {k : Nat} {lsr gf : Nat → Nat} {scratch : St}
  {s : Schedule} {last : Batch} {t : Tenant} {pad : ByteArray} {regs : Sys.KAdmission.Mem}
  {u : S} {rs : List ServiceDma.Reply} {f n g l i : Nat}

/-- A raw dispatch result, not an assumed machine at the restore PC. -/
structure Leg (scratch : St) (gf : Nat → Nat) (job : Bool) (o : Output) (e : Event)
    (y : XSt) (out : Output) : Prop where
  delivered : ServicePlatformIntRun.runAt job o gf = some e
  path : ∀ serial, run serial e.ram 80 (start (cpu job o e)) = some ⟨y,0x100337,0,[]⟩
  returned : ServicePlatformPeerResume.runAt (!job) y scratch = some out
  slot : word (byte y) (BootPair.token job) = BootPair.token job
  pick : word (byte y) 0x101130 = BootPair.token (!job)
  paid : ∀ j, Sys.KBootQuota.Held (view (byte y)) j 1 false

private theorem leg {job o e w y out} (deliver : ServicePlatformIntRun.runAt job o gf = some e)
    (p : Passed o e w y job)
    (slot : word (byte y) (BootPair.token job) = BootPair.token job ∧
      word (byte y) 0x101130 = BootPair.token (!job))
    (paid : ∀ j, Sys.KBootQuota.Held (view (byte w)) j 1 false)
    (ok : ServicePlatformVoluntary.next job o scratch gf 80 = some out) :
    Leg scratch gf job o e y out := by
  simp only [ServicePlatformVoluntary.next,deliver,Option.bind_eq_bind,Option.bind_some,
    ServicePlatformVoluntary.accepted p,ite_true] at ok
  exact ⟨deliver,p.path,ok,slot.1,slot.2,ServicePlatformVoluntaryPreserve.held p.bytes paid⟩

theorem cut {job o e y out} (h : Leg scratch gf job o e y out) (serial : Nat → Nat)
    (j : Nat) (le : j ≤ 80) :
    ∃ z, run serial e.ram j (start (cpu job o e)) = some z ∧
      run serial e.ram (80-j) z = some ⟨y,0x100337,0,[]⟩ ∧
      z.reads = 0 ∧ (z.pc = 0x100337 ↔ j = 80) :=
  ServicePlatformVoluntaryTimeline.cut (h.path serial) rfl rfl j le

/-- On an arbitrary accepted status stream the two voluntary interrupts, two
paid handlers and DONE through OUT contribute this many instructions. The
subtotal excludes delivery, switching, startup and guest execution. -/
theorem safe (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram pad regs x k)
    (ok : ServicePlatformPaidTerminal.run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    ServicePlatformPaidSafety.Safe ram lsr s last k f n g l i u rs ∧
    80+80+n+l+i = 27018+3*u.reads ∧ 27375 ≤ 80+80+n+l+i ∧
    ∃ o e y q d v out, ServicePlatformDma.execute ram scratch s last t = some (o,rs) ∧
      Leg scratch gf false o e y q ∧ Leg scratch gf true q d v out := by
  have p := ServicePlatformPaidSafety.safe h launch ok
  have price := ServicePlatformVoluntaryCharge.price p
  refine ⟨p,price.1,price.2,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,c,_⟩ := ServicePlatformPaidTerminal.recover h
    ServiceModeSwitch.witness ServiceResume.silent ok regs
  cases c.chain with
  | link entry ca _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have two := ca.resumed.selected
    have one := two.delivered.resumed.selected
    obtain ⟨y,v,q,out,a,b,sq,_,ha,hb⟩ := ServicePlatformVoluntaryDma.passes h ca.resumed
    have da := one.delivered.run
    have db := (ServicePlatformVoluntaryEvent.deliver sq true gf).trans two.delivered.run
    have first := leg da a (ServicePlatformVoluntaryPreserve.words one.live a.bytes).2 one.held
        ((ha 80).trans (ite_eq_left rfl))
    have second := leg db b (ServicePlatformVoluntaryPreserve.words two.live b.bytes).2 two.held
        ((hb 80).trans (ite_eq_left rfl))
    exact ⟨_,_,y,q,_,v,out,entry.result.trans (by rw [p.replies]),first,second⟩

#print axioms cut
#print axioms safe
end FormLang.Architecture.ServicePlatformVoluntarySafe
