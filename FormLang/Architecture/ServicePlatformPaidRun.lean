import FormLang.Architecture.ServicePlatformSettleDispatch
import FormLang.Architecture.ServicePlatformVoluntaryDma

/-! Both voluntary handlers run before the paid exits. Only the CPUs returned by their
    dispatchers feed the next stage. The first reads of B follow the last
    reads of A. Neither settlement is replaced by the projected ABI hook. -/
namespace FormLang.Architecture.ServicePlatformPaidRun
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformFirstResume (Output)
open ServicePlatformFinalRun (End)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost (postAt)
open ServicePlatformExitRun (event eventAt)
open ServicePlatformExitGate (Delivered)
open ServicePlatformContinueCall (Entered)
open ServicePlatformFinalGate (Gate)
open ServicePlatformSettleDispatch (Sent dest count)
open ServicePlatformSettleStep (atPC)
open ServicePlatformFrontStep (start)

variable {initial ram m : Bytes} {scratch : St} {gf lsr : Nat → Nat} {s : Schedule}
  {last : Batch} {tenant : Tenant} {x v zr z y : XSt} {i : Bool} {a e : Event}
  {t : S} {j B f g : Nat} {p : ServiceRun.Pair staged B lsr} {b : Output} {r : Sys.KAdmission.Mem}

def accept (lsr : Nat → Nat) (i : Bool) (m : Bytes) (x : XSt) (fuel : Nat) : Option S := do
  let u ← ServicePlatformSettleDispatchRun.run lsr m fuel (start x)
  guard (u.pc = dest i)
  return u

theorem accepted (d : Sent lsr m x t j i y v z r f g) (k : Nat) :
    accept lsr i m x k = if k = count j f g then some (atPC t (output z) (dest i)) else none := by
  by_cases ok : k = count j f g
  · subst k
    simp [accept,d.path,atPC,guard]
  rw [ite_eq_right ok]
  unfold accept
  cases eq : ServicePlatformSettleDispatchRun.run lsr m k (start x) with
  | none => rfl
  | some w =>
    have bad : w.pc ≠ dest i := fun hit => ok ((d.exact k).mp ⟨_,eq,hit⟩)
    simp [guard,bad]

def again (cpu : XSt) (scratch : St) (gf : Nat → Nat) (fuel : Nat) : Option (XSt × Event) := do
  let b ← ServicePlatformPeerResume.runAt true cpu scratch
  let (op,n,m) ← ServicePlatformRejoinFetch.fetch b
  let (z,bytes) ← ServicePlatformShimStep.finishJob .b b op n m
  let (ip,user,w) ← ServicePlatformInvoke.finish fuel z bytes
  let irq ← ServicePlatformExitRun.deliverAt true b.user user ip w gf
  return (user,irq)

theorem second (c : Entered p v zr a scratch b z)
    (ran : ServicePlatformShimStep.finishJob .b b (.load 7 0) 4
      (ServicePlatformContinuePaid.post (byte (output zr))) = some (z,ServicePlatformContinueKeep.memory zr))
    (q : ServicePlatformResultTrace.Pending p v zr a z y m)
    (h : Gate ram zr a b.user (publish y) (postAt .b m) gf e) (k : Nat) :
    again (output zr) scratch gf k = if k = 62 then some (publish y,e) else none := by
  simp only [again,c.resumed.returned.execute,c.resumed.fetch,ran,Option.bind_eq_bind,Option.bind_some]
  by_cases ok : k = 62
  · subst k
    simp only [q.done,Option.bind_some,h.hit,ite_true]; rfl
  · have bad := mt (q.fuel k).mp ok
    cases eq : ServicePlatformInvoke.finish k z (ServicePlatformContinueKeep.memory zr) with
    | none => simp [ok]
    | some => rw [eq] at bad; exact False.elim (bad rfl)

def run (ram : Bytes) (scratch : St) (gf lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (tenant : Tenant) (f n g l : Nat) (ip : Nat := 0x100049) : Option End := do
  let (x,a,rs) ← ServicePlatformVoluntaryDma.execute ram scratch gf s last tenant 80 80 f ip
  let one ← accept lsr false a.ram (ServicePlatformExitGate.handler x a) n
  let (y,e) ← again one.x scratch gf g
  let two ← accept (fun q => lsr (one.reads + q)) true e.ram (ServicePlatformFinalGate.handler y e) l
  return ⟨one,two,two.x,rs⟩

#print axioms accepted
#print axioms second
end FormLang.Architecture.ServicePlatformPaidRun
