import FormLang.Architecture.ServicePlatformFinalRun
import FormLang.Architecture.ServicePlatformFinalClock
import FormLang.Architecture.ServicePlatformFinalCost

/-! A and B on a single admitted launch. Both live serial instruction
counts are fixed before choosing a DMA schedule or a warm root. The final
state is the TEST preceding the DONE branch. The observer checks the live
suffix and models its send, distinct from retiring its instructions. -/
namespace FormLang.Architecture.ServicePlatformFinal
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformFirstResume (Output)
open ServicePlatformRun (Started)
open ServicePlatformFinalRun (End run)
open ServicePlatformShim (Called)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost (postAt)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformShimReturn (publish)
open ServicePlatformExitRun (event eventAt)
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformContinueCall (Entered)
open ServicePlatformFinalGate (Gate)
open ServicePlatformExitOutcome (subtotal)

variable {initial ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr}

/-- Intermediate machines of the two dispatches, publications and exits
are shared. In particular neither guest starts from a fresh loader image. -/
def Chain (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (s : Schedule) (last : Batch) (t : Tenant) (r : End) :=
  ∃ o e w q d v, ∃ out : Output, ∃ z y m yr zr, ∃ b : Output, ∃ z₂ y₂ m₂ yf zf,
    let a := event out.user (publish y) (afterStores m) gf
    let irq := eventAt true b.user (publish y₂) (postAt .b m₂) gf
    ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
    Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
    Delivered ram x v out.user (publish y) (afterStores m) gf a ∧
    Done p x v (publish y) a r.first p.a.m yr zr ∧ Entered p v zr a scratch b z₂ ∧
    ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂ ∧
    Gate ram zr a b.user (publish y₂) (postAt .b m₂) gf irq ∧
    ServicePlatformFinalTail.Done p zr a (publish y₂) irq r.second p.d.m yf zf ∧
    r.cpu = output zf

/-- Check the paired row prices from the real log lengths. The cost excludes
interrupt delivery, route sampling, switch glue, independent quota hooks
and suffix. No wall-clock or device timing claim. -/
def total (k n m : Nat) := subtotal k n + 12 + 62 + 1 + 2 + m + 11284 + 21

structure Complete (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (k j : Nat) (s : Schedule) (last : Batch) (t : Tenant)
    (r : End) : Prop where
  chain : Chain ram x scratch gf retire p s last t r
  exact : ∀ f n g l, run ram scratch gf lsr s last t f n g l =
    if f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m then some r else none
  replies : r.replies = (ServiceDma.run (requests last s) ram).2
  exterior : ∀ i, ¬ ServicePlatform.reserved i →
    byte r.cpu i = (ServiceDma.run (requests last s) ram).1 i
  wipe : ∀ tenant i, Sys.KBootPages.privateByte tenant i → byte r.cpu i = 0
  dead : r.cpu.m.mem 0x109000 = 0 ∧ r.cpu.m.mem 0x113000 = 0
  selected : r.cpu.r 0 = 0
  next : (if r.cpu.zf then BootCallSite.service.donePC else BootCallSite.service.resumePC) = 0x101044
  tables : ServicePlatformUserTables.Tables (byte r.cpu)
  code : ServicePlatformFinalText.Linked (byte r.cpu)
  checked : ServicePlatformFinalConsole.Checked lsr B r.first r.second j
  observed : r.observe lsr B = some (wire,33,j)
  prices : p.a.m = 715 + 3*r.first.reads ∧ p.d.m = 716 + 3*r.second.reads
  price : total k p.a.m p.d.m = p.counted + 44 + (k+49) + 6
  bound : total k p.a.m p.d.m ≤ 23685 + 2 * BootSerialReturn.rowBound B

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (io : ServicePlatformConsole.Console p j)
    (s : Schedule) (last : Batch) (t : Tenant) (len : s.length = k+49) :
    ∃ r, Complete ram x scratch gf retire p k j s last t r := by
  obtain ⟨o,e,w,q,d,v,out,z,y,m,row,n,yr,zr,b,z₂,y₂,m₂,entry,c,r,g,done,called,pending,_,_,ext,prior⟩ :=
    ServicePlatformResult.first h start uart s last t len
  have gate := ServicePlatformFinalGate.complete h c r g done called pending
  obtain ⟨second,l,yf,zf,finish⟩ := ServicePlatformFinalTail.finish gate p uart
  have a := done.report.run
  rw [g.serial] at a
  have costA : n = p.a.m := ServicePlatformFinalClock.compare p uart g.sample a done.report.pc
  have bRun := finish.report.run
  rw [gate.serial] at bRun
  have costB : l = p.d.m := ServicePlatformFinalClock.compareB p uart gate.sample bRun finish.report.pc
  subst n l
  have code := ServicePlatformFinalText.linked h (ServicePlatformFinalTail.kept gate finish)
  let replies := (ServiceDma.run (requests last s) ram).2
  refine ⟨⟨row,second,output zf,replies⟩,?_,
    ServicePlatformFinalRun.exact prior done.matchesReads gate finish,rfl,
    ServicePlatformFinalTail.exterior gate finish ext,finish.retired.both,finish.retired.dead,
    finish.retired.selected,finish.retired.next,ServicePlatformFinalTail.tables gate finish,code,
    ServicePlatformFinalConsole.checked p uart io done.matchesRow finish.matchesRow,
    ServicePlatformFinalRun.observed p io done finish code replies,?_,
    ServicePlatformFinalCost.price p _ _ _ rfl rfl,
    ServicePlatformFinalCost.bound start _ _ done.report.bound finish.report.bound⟩
  · exact ⟨o,e,w,q,d,v,out,z,y,m,yr,zr,b,z₂,y₂,m₂,yf,zf,entry,c,r,g,done,called,pending,gate,finish,rfl⟩
  · change p.a.m = 715 + 3*row.reads ∧ p.d.m = 716 + 3*second.reads
    rw [done.matchesReads,finish.matchesReads]
    exact ServicePlatformFinalClock.price p

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (s : Schedule) (last : Batch) (t : Tenant) (f n g l : Nat) :
    (run ram scratch gf lsr s last t f n g l).isSome ↔
      s.length = k+49 ∧ f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m := by
  by_cases len : s.length = k+49
  · obtain ⟨_,io⟩ := ServicePlatformConsole.console p uart
    obtain ⟨r,c⟩ := first h start uart io s last t len
    rw [c.exact,and_iff_right len]
    split
    · next ok => exact iff_of_true rfl ok
    · next bad => exact iff_of_false (by decide) bad
  · rw [ServicePlatformFinalRun.wrong_length h start len]
    simp [len]

theorem execute (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook) (uart : Within B lsr) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      ∀ s last t, s.length = k+49 → ∃ r, Complete ram x scratch gf retire p k j s last t r := by
  obtain ⟨p,x,k,j,start,io⟩ := ServicePlatformConsole.execute h ready scratch gf retire uart
  exact ⟨p,x,k,j,start,io,first h start uart io⟩

#print axioms first
#print axioms exact_length
#print axioms execute
end FormLang.Architecture.ServicePlatformFinal
