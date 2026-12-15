import FormLang.Architecture.ServicePlatformExitDma
import FormLang.Architecture.ServicePlatformExitSteps
import FormLang.Architecture.ServicePlatformExitReturn
import FormLang.Architecture.ServicePlatformExitFrame

/-! A single staged path to A's terminal dispatch. The interrupt stubs and
UART row are linked to live bytes. The handler samples the route, uses the
warm supervisor projection and accounts for retirement with separate ledger
calls. The returned output selects B but has not yet switched to B's CR3. -/
namespace FormLang.Architecture.ServicePlatformExitOutcome
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformDma (Schedule Batch roots requests merge)
open ServicePlatformShim (Called)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformShimReturn (publish)
open ServicePlatformInitBytes (byte)
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformExitReset (output)
open ServicePlatformExitRun (event)
open ServicePlatformIntRun (Event)
open BootSerialReturn (Within S)

variable {initial ram m : Bytes} {x v z y yr zr : XSt} {B k n : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch u : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {a : Event} {row : S}

/-- A reset path from the actual serial return, including its translated RET.
The stepper decodes at each byte PC from the current projected word memory. -/
theorem reset {s : XSt} (d : Delivered ram x v u s m gf a) (o : Done p x v s a row n yr zr) :
    ServicePlatformStep.Trace 0x100cb0 (ServicePlatformExitReport.entry row)
      0x100521 (ServicePlatformInitABI.back yr) 11284 :=
  (ServicePlatformExitSteps.trace d o).trans
    (ServicePlatformStep.Steps.one trivial (ServicePlatformExitReturn.step d o))

/-- Startup, two yield dispatches, the A shim, guest including RET, two
stores, a decoded receipt, reset including RET and the terminal dispatcher.
Excludes delivery, wrapper glue, switch/restore and separate quota calls.
This is a component subtotal, not elapsed time. -/
def subtotal (k n : Nat) := k + 49 + 44 + 12 + 60 + 1 + 2 + n + 11284 + 22

theorem bound {s : XSt} (start : Started ram mode scratch gf retire p x k)
    (o : Done p x v s a row n yr zr) : subtotal k n ≤ 12303 + BootSerialReturn.rowBound B := by
  have pre := (start.launch ram gf).bound
  have serial := o.report.bound
  unfold subtotal
  omega

theorem exterior {s : XSt} {dev quiet : Bytes} (d : Delivered ram x v u s m gf a)
    (o : Done p x v s a row n yr zr) (eq : a.ram = merge quiet dev) :
    ∀ j, ¬ ServicePlatform.reserved j → byte (output zr) j = dev j := by
  intro j hj
  have span := hj
  unfold ServicePlatform.reserved at span
  rw [ServicePlatformExitFrame.off d o j (by omega) (by omega) (by omega),eq,
    ServicePlatformDma.outside _ _ _ hj]

/-- No independent replay of the serial or reset phases. -/
def run (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) (fuel budget : Nat) : Option (S × XSt × List ServiceDma.Reply) := do
  let (guest,irq,replies) ← ServicePlatformExitDma.execute ram scratch gf s last t fuel
  let (receipt,selected) ← ServicePlatformExitTail.run lsr guest irq budget
  return (receipt,selected,replies)

def Complete (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (k : Nat) (s : Schedule) (last : Batch) (t : Tenant) :=
  let dev := ServiceDma.run (requests last s) ram
  ∃ o e w q d v, ∃ out : ServicePlatformFirstResume.Output, ∃ z y m row n yr zr,
    let a := event out.user (publish y) (afterStores m) gf
    ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
    Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
    Delivered ram x v out.user (publish y) (afterStores m) gf a ∧
    Done p x v (publish y) a row n yr zr ∧ subtotal k n ≤ 12303 + BootSerialReturn.rowBound B ∧
    (∀ j, ¬ ServicePlatform.reserved j → byte (output zr) j = dev.1 j) ∧
    ∀ f b, run ram scratch gf lsr s last t f b =
      if f = 60 ∧ b = n then some (row,output zr,dev.2) else none

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (s : Schedule) (last : Batch) (t : Tenant) (len : s.length = k+49) :
    Complete ram x scratch gf retire p k s last t := by
  obtain ⟨o,e,w,q,d,v,out,z,y,m,_,_,entry,c,r,g,fire,_,same⟩ :=
    ServicePlatformExitDma.first h start s last t len
  obtain ⟨row,n,yr,zr,done⟩ := ServicePlatformExitTail.finish g p uart
  refine ⟨o,e,w,q,d,v,out,z,y,m,row,n,yr,zr,entry,c,r,g,done,bound start done,
    exterior g done same,?_⟩
  intro f b
  simp only [run,fire f,Option.bind_eq_bind]
  split
  · next good =>
    rw [Option.bind_some]
    simp only [done.exact b,and_iff_right good]
    split <;> rfl
  · next bad => rw [ite_eq_right (fun h => bad h.1)]; rfl

/-- An accepted execution cannot use an incorrect launch schedule or
pre-RET budget. For a valid schedule there is exactly one row budget. -/
theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (s : Schedule) (last : Batch) (t : Tenant) (f : Nat) :
    (∃ b, (run ram scratch gf lsr s last t f b).isSome ∧
      ∀ j, (run ram scratch gf lsr s last t f j).isSome → j = b) ↔
      s.length = k+49 ∧ f = 60 := by
  constructor
  · rintro ⟨b,yes,_⟩
    apply (ServicePlatformExitDma.exact_length h start s last t f).mp
    cases eq : ServicePlatformExitDma.execute ram scratch gf s last t f with
    | none => simp [run,eq] at yes
    | some => rfl
  · rintro ⟨len,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,n,_,_,_,_,_,_,_,_,_,result⟩ := first h start uart s last t len
    refine ⟨n,by simp [result],?_⟩
    intro b ok
    by_cases eq : b = n
    · exact eq
    · simp [result,eq] at ok

/-- The pair, console and launch are chosen before the schedule or final
batch. No caller-supplied ledger, IRQ, guest or reset state is required. -/
theorem execute (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook) (uart : Within B lsr) :
    ∃ (p : ServiceRun.Pair staged B lsr) (x : XSt) (k j : Nat),
      Started ram mode scratch gf retire p x k ∧ ServicePlatformConsole.Console p j ∧
      p.counted + 44 + (k+49) ≤ 23679 + 2 * BootSerialReturn.rowBound B ∧
      ∀ s last t, s.length = k+49 → Complete ram x scratch gf retire p k s last t := by
  obtain ⟨p,x,k,j,start,io⟩ := ServicePlatformConsole.execute h ready scratch gf retire uart
  exact ⟨p,x,k,j,start,io,ServicePlatformShimOutcome.bound start,first h start uart⟩

open ServicePlatformDma in
/-- The sample exterior byte survives the reset and terminal reload. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k n : Nat) (row : S) (w : XSt),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      subtotal k n ≤ 13221 ∧
      run ram scratch gf (fun _ => 0x20) (Example.busy (k+48)) Example.last .b 60 n =
        some (row,w,Example.transcript (k+48)) ∧
      ServicePortLog.writes row.log = Receipt.line 0x201000 1 42 ∧ row.reads = 52 ∧
      (∀ j, Sys.KBootPages.privateByte .a j → byte w j = 0) ∧
      w.r 0 = 0x113000 ∧ w.m.mem 0x109000 = 0 ∧ byte w 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,_,start,_⟩ := ServicePlatformDma.witness initial scratch gf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,row,n,_,zr,_,_,_,_,done,time,ext,result⟩ :=
    first h start BootSerialReturn.within_ready (Example.busy (k+48)) Example.last .b (by simp [Example.busy])
  obtain ⟨value,replies⟩ := Example.observed ram (k+48)
  refine ⟨zero,p,x,k,n,row,output zr,start,time,?_,done.receipt,?_,done.retired.clean,
    done.retired.selected,done.retired.dead,?_⟩
  · rw [result,ite_eq_left (And.intro rfl rfl),replies]
  · exact Nat.le_antisymm done.reads.2 done.reads.1
  · exact (ext _ (by unfold ServicePlatform.reserved; decide)).trans value

#print axioms execute
#print axioms exact_length
#print axioms witness
#print axioms reset
#print axioms bound
#print axioms exterior
#print axioms first
end FormLang.Architecture.ServicePlatformExitOutcome
