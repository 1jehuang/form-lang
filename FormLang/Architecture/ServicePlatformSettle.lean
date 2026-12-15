import FormLang.Architecture.ServicePlatformRouteCharge
import FormLang.Architecture.ServicePlatformSettlePair
import FormLang.Architecture.ServicePlatformSettleStop

/-! The actual quota CALLs following each reset. The endpoint is the register
    reload just before dispatch. Each handler is tied to its original normalized
    entry, returned CPU and local stream. This does not yet thread changed
    stack and quota words from one entry to the other. -/
namespace FormLang.Architecture.ServicePlatformSettle
open Backend.X64 BootByteWalk Hardware
open BootSerialReturn (S)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open Sys.KAdmission (Mem)
open ServicePlatformDma (Schedule Batch)
open ServicePlatformFinalRun (End)
open ServicePlatformInitReset (ledger)
open ServicePlatformInitABI (back)
open ServicePlatformSettleStep (atPC)
open ServicePlatformFrontStep (start)
open ServicePlatformSettleOuter (result)
open ServicePlatformSettleReload (args)
open Sys.KBootQuota (Held Call Same select)
open ServicePlatformSettleRun (run extend trans)
open ServicePlatformSettlePair (Pair)

variable {initial ram m : Bytes} {x y v : XSt} {t : S} {lsr gf : Nat → Nat}
  {scratch : St} {s : Schedule} {last : Batch} {tenant : Tenant} {r : Mem} {i : Bool}
  {u : S} {rs : List ServiceDma.Reply} {f n g l j k : Nat}

/-- Keep both native charges and the real ledger between the two calls. -/
structure Settled (lsr : Nat → Nat) (m : Bytes) (x : XSt) (t : S) (j : Nat)
    (i : Bool) (y v : XSt) (r : Mem) (f g : Nat) : Prop where
  trace : ServicePlatformSettleStart.Trace lsr m x t j i y
  calls : ∃ z w a, Pair m (back y) t i z w v a f g ∧
    Call r i .finish (select (ledger (back y)) i) a 1 ∧ Call r i .reserve a a 0

def count (j : Nat) (i : Bool) (f g : Nat) := ServicePlatformHandler.count j + ServicePlatformSettlePair.cost i f g

theorem settle (h : ServicePlatform.Handoff initial ram) (tr : ServicePlatformSettleStart.Trace lsr m x t j i y)
    (txt : ServicePlatformSettleDecision.Text ram (back y)) (r : Mem) :
    ∃ v f g, Settled lsr m x t j i y v r f g := by
  obtain ⟨z,w,v,a,f,g,p,ok,deny⟩ := ServicePlatformSettlePair.pair h tr.ready txt t r
  exact ⟨v,f,g,tr,z,w,a,p,ok,deny⟩

namespace Settled
variable (d : Settled lsr m x t j i y v r f g)
include d

theorem path : run lsr m (count j i f g) (start x) = some (atPC t (args (result i v)) 0x100310) := by
  obtain ⟨_,_,_,p,_⟩ := d.calls
  have pre : run lsr m (ServicePlatformHandler.count j) (start x) = some (atPC t (back y) 0x100521) := extend d.trace.run
  have post := (p.run lsr).1
  exact @ServicePlatformSettleRun.trans lsr m (ServicePlatformHandler.count j) (ServicePlatformSettlePair.cost i f g) (start x)
    (atPC t (back y) 0x100521) (atPC t (args (result i v)) 0x100310) pre post

theorem exact (k : Nat) : (∃ w, run lsr m k (start x) = some w ∧ w.pc = 0x100310) ↔
    k = count j i f g := ServicePlatformSettleStop.exact d.path rfl k

theorem ledger_ok : Held (ledger (args (result i v))) i 1 true ∧
    BootQuotaChain.NoReplay (ledger (args (result i v))) i ∧
    Same (!i) (ledger (back y)) (ledger (args (result i v))) := by
  obtain ⟨_,_,_,p,_⟩ := d.calls
  exact p.holds

/-- SCAS iterations count individually in this projection. -/
theorem price : ServicePlatformSettlePair.cost i f g = (if i then 1058 else 1057) + f + g ∧ f ≤ 164 ∧ g ≤ 164 := by
  obtain ⟨_,_,_,p,_⟩ := d.calls
  refine ⟨?_,p.finish.bound,p.stale.bound⟩
  unfold ServicePlatformSettlePair.cost ServicePlatformSettlePass.price
  cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

end Settled

theorem handlers (h : ServicePlatform.Handoff initial ram)
    (ok : ServicePlatformTerminalRun.run ram scratch gf lsr s last tenant f n g l j = some (u,rs))
    (r : Mem) : ∃ (e : End), ∃ m a p b y z v w f₁ g₁ f₂ g₂,
      ServicePlatformFinalRun.run ram scratch gf lsr s last tenant f n g l = some e ∧
      Settled lsr m a e.first n false y v r f₁ g₁ ∧
      Settled (fun q => lsr (e.first.reads + q)) p b e.second l true z w r f₂ g₂ ∧
      ServicePlatformFinalAccounts.Closed e.first y (ServicePlatformExitReport.entry e.second) z r ∧
      ServicePlatformDoneStep.Path lsr (ServicePlatformDoneLive.start e) u j := by
  obtain ⟨e,m,a,p,b,y,z,run,left,right,txtA,txtB,closed,done⟩ := ServicePlatformRouteCharge.handlers h ok
  obtain ⟨v,f₁,g₁,one⟩ := settle h left txtA r
  obtain ⟨w,f₂,g₂,two⟩ := settle h right txtB r
  exact ⟨e,m,a,p,b,y,z,v,w,f₁,g₁,f₂,g₂,run,one,two,closed r,done⟩

#print axioms settle
#print axioms Settled.path
#print axioms Settled.exact
#print axioms Settled.ledger_ok
#print axioms Settled.price
#print axioms handlers
end FormLang.Architecture.ServicePlatformSettle
