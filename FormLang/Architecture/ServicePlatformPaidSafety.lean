import FormLang.Architecture.ServicePlatformPaidTerminal
import FormLang.Architecture.ServicePlatformPaidKeep
import FormLang.Architecture.ServicePlatformPaidBudget
import FormLang.Architecture.ServicePlatformPaidTotal
import FormLang.Architecture.ServicePlatformSerialCosts

/-! Success on an arbitrary raw UART schedule, without readiness or timing premises. -/
namespace FormLang.Architecture.ServicePlatformPaidSafety
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformFinalRun (End)
open ServicePlatformPaidTerminal (run)
open ServicePlatformSerialBudget (Costs)
open ServicePlatformIntQuota (view)
open ServicePlatformTerminalReply (release)
open ServicePortLog (writes)

variable {initial ram : Bytes} {x : XSt} {k j : Nat} {lsr gf : Nat → Nat} {scratch : St}
variable {s : Schedule} {last : Batch} {t : Tenant} {r : End}
  {pad : ByteArray} {regs : Sys.KAdmission.Mem} {u : S} {rs : List ServiceDma.Reply}
  {f n g l i : Nat}

/-- Both handler budgets include the quota instructions. Only the serial
sub-counts vary with the status stream. No cycle or deadline assertion. -/
def Budget (lsr : Nat → Nat) (j n l i : Nat) : Prop :=
  ∃ a b, Costs lsr j a b i ∧ n = 12627+a ∧ l = 12627+b

theorem fixed {j' n' l' i'} (a : Budget lsr j n l i) (b : Budget lsr j' n' l' i') :
    j = j' ∧ n = n' ∧ l = l' ∧ i = i' := by
  obtain ⟨_,_,ca,rfl,rfl⟩ := a
  obtain ⟨_,_,cb,rfl,rfl⟩ := b
  obtain ⟨rfl,rfl,rfl,rfl⟩ := ServicePlatformSerialBudget.unique ca cb
  exact ⟨rfl,rfl,rfl,rfl⟩

structure Safe (ram : Bytes) (lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (k f n g l i : Nat) (u : S) (rs : List ServiceDma.Reply) : Prop where
  length : s.length = k+49
  guests : f = 60 ∧ g = 62
  budget : Budget lsr u.reads n l i
  subtotal : n+l+i = 26858+3*u.reads
  lower : 27215 ≤ n+l+i
  release : ServicePlatformTerminalReply.release u = some (some 42,some 255)
  wire : writes u.log = Backend.X64StagedRun.wire
  out : u.log.getLast? = some (.wr 0xf4 16)
  pc : u.pc = 0x10106a
  retained : ServicePlatformTerminal.Kept ram s last u
  closed : ∀ job, Sys.KBootQuota.Held (view (byte u.x)) job 1 true ∧
    BootQuotaChain.NoReplay (view (byte u.x)) job
  replies : rs = (ServiceDma.run (requests last s) ram).2

theorem safe (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram pad regs x k)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    Safe ram lsr s last k f n g l i u rs := by
  obtain ⟨good,same,w,p,y,q,r,st,io,d,rsEq,len,fEq,nEq,gEq,lEq,iEq⟩ :=
    ServicePlatformPaidTerminal.recover h ServiceModeSwitch.witness ServiceResume.silent ok regs
  obtain ⟨_,rfl⟩ := launch.unique (st.launch ram gf)
  subst n l i
  have cost : Costs lsr u.reads p.a.m p.d.m (ServicePlatformDone.fuel p u.reads) :=
    ServicePlatformSerialCosts.move (ServicePlatformPaidBudget.actual p w io)
      (fun a ha => by rw [same a ha])
  obtain ⟨keep,closed⟩ := ServicePlatformPaidKeep.kept h d d.report.trace
  exact ⟨len,⟨fEq,gEq⟩,⟨_,_,cost,rfl,rfl⟩,ServicePlatformPaidTotal.price cost,
    ServicePlatformPaidTotal.lower cost,ServicePlatformTerminalReply.accepted d.report,d.report.written,
    d.report.event,d.report.pc,keep,closed,rsEq.trans d.replies⟩

/-- Even on a non-progressing device no second successful price or stale
receipt can be manufactured by changing the inputs after the last poll. -/
theorem future {other : Nat → Nat} {f' n' g' l' i' v qs}
    (h : ServicePlatform.Handoff initial ram)
    (a : run ram scratch gf lsr s last t f n g l i = some (u,rs))
    (agree : ∀ q, q < u.reads → other q = lsr q)
    (b : run ram scratch gf other s last t f' n' g' l' i' = some (v,qs)) :
    f = f' ∧ n = n' ∧ g = g' ∧ l = l' ∧ i = i' ∧ u = v ∧ rs = qs := by
  obtain ⟨_,_,launch⟩ := ServicePlatformLaunch.uniform h
  have first := ServicePlatformPaidTerminal.transfer a agree
  have left := safe h (launch ram gf) first
  have right := safe h (launch ram gf) b
  obtain ⟨_,hn,hl,hi⟩ := fixed left.budget right.budget
  have hf := left.guests.1.trans right.guests.1.symm
  have hg := left.guests.2.trans right.guests.2.symm
  refine ⟨hf,hn,hg,hl,hi,?_⟩
  rw [hf,hn,hg,hl,hi] at first
  exact Prod.mk.inj (Option.some.inj (first.symm.trans b))

#print axioms fixed
#print axioms safe
#print axioms future
end FormLang.Architecture.ServicePlatformPaidSafety
