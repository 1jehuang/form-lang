import FormLang.Architecture.ServicePlatformInvokeTrace
import FormLang.Architecture.ServicePlatformInvokeFuel
import FormLang.Architecture.ServicePlatformInvokeStatus

/-! A's loaded wrapper and exit sites after both yields. The byte machine
must reach the RET with exactly the supplied body fuel. The terminal PC
is the continuation of the decoded INT 129, not a claim of delivery. -/
namespace FormLang.Architecture.ServicePlatformInvoke
open Backend.X64 Backend.X64ShippedAccept
open BootByteWalk (Bytes word)
open Sys.KBootPages (Tenant)
open ServicePlatformRun (Started)
open ServicePlatformShim (Called memory)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformInvokeTrace (ProtectedState)
open ServicePlatformInvokeStatus (pair)
open ServicePlatformInvokeFuel (attempt)

variable {initial ram m : Bytes} {x v y z : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {scratch : Sys.X86Trap.St} {p : ServiceRun.Pair staged B lsr} {o e w q d out}

def finish (n : Nat) (z : XSt) (m : Bytes) := do
  let (pc,x,b) ← attempt n 0x200050 z m
  ServicePlatformInvokeExit.finish pc x b

def execute (ram : Bytes) (scratch : Sys.X86Trap.St) (gf : Nat → Nat) (ts : List Tenant)
    (t : Tenant) (n : Nat) := do
  let (z,m) ← ServicePlatformShim.execute ram scratch gf ts t
  finish n z m

/-- Retain the pre-RET RAM m. The first and second stores follow in order,
so the status-only interval is not identified with receipt publication. -/
structure Pending (p : ServiceRun.Pair staged B lsr) (x v z y : XSt) (m : Bytes) : Prop where
  trace : ServicePlatformInvokeTrace.Trace p x v z y m
  returned : attempt 60 0x200050 z (memory v) = some (0x200039,exec1 .ret y,m)
  done : finish 60 z (memory v) = some (0x200044,publish y,afterStores m)
  first : ProtectedState x v (ServicePlatformInvokePost.put m 0 1)
  values : pair m = (41,1) ∧ pair (ServicePlatformInvokePost.put m 0 1) = (1,1) ∧
    pair (afterStores m) = (1,42)
  result : pair (afterStores m) = ((publish p.a.guest.z).m.mem (Placement.dataPA .a),
    (publish p.a.guest.z).m.mem (Placement.dataPA .a + 8))

theorem complete (c : Called ram x scratch gf retire p o e w q d v out z)
    (text : ServicePlatformInvokeText.Text (memory v)) : ∃ y m, Pending p x v z y m := by
  obtain ⟨y,m,r⟩ := ServicePlatformInvokeTrace.trace c text
  have ret : attempt 60 0x200050 z (memory v) = some (0x200039,exec1 .ret y,m) := by
    rw [attempt,r.body]; exact r.ret
  refine ⟨y,m,r,ret,?_,ServicePlatformInvokeTrace.protect c (ServicePlatformInvokeStatus.off r.keeps),
    ServicePlatformInvokeStatus.status c.finalPages r.keeps,?_⟩
  · rw [finish,ret]; exact r.ordered.finish_eq
  · obtain ⟨a,b,_⟩ := ServicePlatformShimOutcome.matched p r.outcome
    exact Prod.ext ((r.words _ (by decide) (by decide)).trans a)
      ((r.words _ (by decide) (by decide)).trans b)

theorem Pending.fuel (h : Pending p x v z y m) (n : Nat) :
    (finish n z (memory v)).isSome ↔ n = 60 := by
  constructor
  · intro ok
    apply (ServicePlatformInvokeFuel.exact_length h.returned).mp
    cases eq : attempt n 0x200050 z (memory v) with
    | none => simp [finish,eq] at ok
    | some => rfl
  · rintro rfl; rw [h.done]; rfl

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e w q d v out z y m, ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      Called ram x scratch gf retire p o e w q d v out z ∧ Pending p x v z y m ∧
      execute ram scratch gf ts t 60 = some (0x200044,publish y,afterStores m) := by
  obtain ⟨o,e,w,q,d,v,out,z,entry,c,call⟩ := ServicePlatformShim.first h start ts t len
  obtain ⟨y,m,r⟩ := complete c (ServicePlatformInvokeText.quiet h start entry c)
  refine ⟨o,e,w,q,d,v,out,z,y,m,entry,c,r,?_⟩
  rw [execute,call]; exact r.done

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) (n : Nat) :
    (execute ram scratch gf ts t n).isSome ↔ ts.length = k+49 ∧ n = 60 := by
  by_cases len : ts.length = k+49
  · obtain ⟨_,_,_,_,_,_,_,_,entry,c,call⟩ := ServicePlatformShim.first h start ts t len
    obtain ⟨_,_,r⟩ := complete c (ServicePlatformInvokeText.quiet h start entry c)
    rw [execute,call,and_iff_right len]
    exact r.fuel n
  · have fail := mt (ServicePlatformShim.exact_length h start ts t).mp len
    cases eq : ServicePlatformShim.execute ram scratch gf ts t with
    | none => simp [execute,eq,len]
    | some => exact False.elim (fail (by rw [eq]; rfl))

#print axioms complete
#print axioms Pending.fuel
#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformInvoke
