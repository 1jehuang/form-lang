import FormLang.Architecture.ServicePlatformTerminalRun
import FormLang.Architecture.ServicePlatformTerminalReply
import FormLang.Architecture.ServicePlatformDoneScope

/-! A common, projected end-to-end contract for all successful schedules.
The reset quota calls are separate ABI proofs on the same reset endpoints.
Only the instruction slices in total and fuel contribute to the charge. -/
namespace FormLang.Architecture.ServicePlatformTerminal
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within Uart)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)
open ServicePlatformFinalRun (End)
open ServicePlatformFinal (Complete total)
open ServicePlatformDoneLive (start Off)
open ServicePlatformDoneStep (Path step)
open ServicePortLog (writes)
open ServicePlatformDone (Report fuel)
open ServicePlatformTerminalReply (release)
open ServicePlatformTerminalRun (run)

variable {initial ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch} {t : Tenant} {r : End}

/-- A private-page, inactive slot, translation and exterior DMA invariant.
No claim about shared scratch, cache residue or register zeroization. -/
structure Kept (ram : Bytes) (s : Schedule) (last : Batch) (u : S) : Prop where
  wiped : ∀ i a, Sys.KBootPages.privateByte i a → byte u.x a = 0
  inactiveA : u.x.m.mem 0x109000 = 0
  inactiveB : u.x.m.mem 0x113000 = 0
  tables : ServicePlatformUserTables.Tables (byte u.x)
  exterior : ∀ i, ¬ ServicePlatform.reserved i →
    byte u.x i = (ServiceDma.run (requests last s) ram).1 i

/-- Even changing the device to one which stalls forever cannot break
this invariant at a successful prefix following B's dispatcher. -/
theorem kept (h : Complete ram x scratch gf retire p k j s last t r)
    {oracle v n} (pre : Path oracle (start r) v n) : Kept ram s last v := by
  obtain ⟨live,pc,_⟩ := ServicePlatformDoneLive.initial h
  obtain ⟨wipe,a,b,tables,out⟩ := ServicePlatformDoneFrame.retained h
    (ServicePlatformDoneScope.frame live pc pre)
  exact ⟨wipe,a,b,tables,out⟩

theorem accounts (h : Complete ram x scratch gf retire p k j s last t r) :
    ∃ a b, ∀ f, ServicePlatformFinalAccounts.Closed r.first a (ServicePlatformExitReport.entry r.second) b f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,first,_,_,_,second,_⟩ := h.chain
  exact ⟨_,_,second.close first⟩

structure Finished (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (k j : Nat) (s : Schedule) (last : Batch) (t : Tenant)
    (r : End) (u : S) : Prop where
  prior : Complete ram x scratch gf retire p k j s last t r
  out : Report p j r u
  exact : ∀ f n g l i, run ram scratch gf lsr s last t f n g l i =
    if f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m ∧ i = fuel p j then some (u,r.replies) else none
  reply : release u = some (some 42,some 255)
  preserved : Kept ram s last u
  cuts : ∀ i, i < fuel p j → ∃ v, Path lsr (start r) v i ∧ Path lsr v u (fuel p j - i) ∧
    release v = none ∧ Kept ram s last v
  subtotal : total k p.a.m p.d.m + fuel p j = k + 24460 + 3*j
  bound : total k p.a.m p.d.m + fuel p j ≤ 25289 + 357*B

theorem finish (st : Started ram mode scratch gf retire p x k)
    (h : Complete ram x scratch gf retire p k j s last t r) (uart : Within B lsr) :
    ∃ u, Finished ram x scratch gf retire p k j s last t r u := by
  obtain ⟨u,d⟩ := ServicePlatformDone.execute h uart
  have c := ServicePlatformDonePrice.price h st d.price
  refine ⟨u,h,d,ServicePlatformTerminalRun.exact h d,ServicePlatformTerminalReply.accepted d,
    kept h d.trace,?_,c.1,c.2⟩
  intro i lt
  obtain ⟨v,pre,post⟩ := ServicePlatformDoneCuts.split d.trace i (Nat.le_of_lt lt)
  exact ⟨v,pre,post,ServicePlatformTerminalReply.earlier d pre lt,kept h pre⟩

theorem execute (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook) (uart : Within B lsr) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      ∀ s last t, s.length = k+49 → ∃ r u, Finished ram x scratch gf retire p k j s last t r u := by
  obtain ⟨p,x,k,j,st,io,all⟩ := ServicePlatformFinal.execute h ready scratch gf retire uart
  refine ⟨p,x,k,j,st,io,?_⟩
  intro s last t len
  obtain ⟨r,c⟩ := all s last t len
  exact ⟨r,finish st c uart⟩

#print axioms kept
#print axioms accounts
#print axioms finish
#print axioms execute
end FormLang.Architecture.ServicePlatformTerminal
