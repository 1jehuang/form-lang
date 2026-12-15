import FormLang.Architecture.ServicePlatformSettle
import FormLang.Architecture.ServicePlatformSettleReady
import FormLang.Architecture.ServicePlatformSettleDispatchText
import FormLang.Architecture.ServicePlatformSettleDispatchBody
import FormLang.Architecture.ServicePlatformSettleDispatchRun
import FormLang.Architecture.ServicePlatformSettleDispatchEffect
import FormLang.Architecture.ServicePlatformSettleDispatchLedger
import FormLang.Architecture.ServicePlatformSettleToken

/-! Start from the original normalized handler, execute both live quota calls,
    then dispatch on their actual return state. The run stops before peer resume
    or the DONE banner. The model counts each compare of the repeated scan. -/
namespace FormLang.Architecture.ServicePlatformSettleDispatch
open Backend.X64 BootByteWalk
open BootSerialReturn (S)
open Sys.KAdmission (Mem)
open ServicePlatformInitReset (ledger)
open ServicePlatformSettleStep (atPC)
open ServicePlatformFrontStep (start)
open ServicePlatformSettleOuter (result)
open ServicePlatformSettleReload (args)
open ServicePlatformSettle (Settled)
open ServicePlatformSettleDispatchLedger (Frame)
open ServicePlatformSettleDispatchRun (run step trans caller native extend)
open BootCallSite (service issue reload nextPC)
open ServicePlatformExitReset (output)
open BootPair (token)

variable {m : Bytes} {x y v z : XSt} {t : S} {lsr : Nat → Nat} {r : Mem} {i : Bool}
  {f g j k : Nat}

def dest (i : Bool) := if i then 0x101044 else 0x100337

def work (i : Bool) := if i then 21 else 22

def schedule (i : Bool) (v : XSt) := args (result i v)

def count (j f g : Nat) := 12426 + j + f + g

/-- The extra comparison on the B path is balanced by the shorter dispatch. -/
structure Sent (lsr : Nat → Nat) (m : Bytes) (x : XSt) (t : S) (j : Nat) (i : Bool)
    (y v z : XSt) (r : Mem) (f g : Nat) : Prop where
  settled : Settled lsr m x t j i y v r f g
  branch : XSteps Dispatch.program 0 (issue service (schedule i v)) 24 z (work i)
  ret : Guest.RetAccess.destination z = some 0x100326
  selected : (output z).r 0 = if i then 0 else 0x113000
  next : nextPC service z = dest i
  dead : (output z).m.mem (token i) = 0
  root : (output z).m.cr3 = y.m.cr3
  frame : Frame i (schedule i v) (output z)

theorem send (d : Settled lsr m x t j i y v r f g)
    (peer : word m (token (!i)) = if i then 0 else 0x113000) :
    ∃ z, Sent lsr m x t j i y v z r f g := by
  obtain ⟨_,_,_,p,_⟩ := d.calls
  have read := ServicePlatformSettleToken.token d.trace p peer
  have rd := ServicePlatformSettleReady.ready d.trace p
  obtain ⟨z,k,path,time,ret,sel,pc,dead,cr,fr⟩ := ServicePlatformSettleDispatchEffect.execute rd
  rw [read,ServicePlatformSettleToken.exact] at time
  subst k
  have root : (schedule i v).m.cr3 = y.m.cr3 := p.cpu.2.2.cr3
  refine ⟨z,d,path,ret,sel.trans read,?_,dead,cr.trans root,fr⟩
  rw [pc,read]
  cases i <;> rfl

private theorem dispatch (lsr : Nat → Nat) (t : S)
    (snapshot : ServicePlatformYieldText.Text m) (rd : BootCallSite.Ready x i false)
    (txt : ServicePlatformYieldText.Text (ServicePlatformInitBytes.byte x))
    (path : XSteps Dispatch.program 0 (issue service x) 24 z k)
    (ret : Guest.RetAccess.destination z = some 0x100326) :
    run lsr m (5+(k+1)+3) (atPC t x 0x100310) = some (atPC t (output z) (nextPC service z)) := by
  have en := caller lsr (ServicePlatformSettleDispatchStep.enter snapshot t x)
  have body := native lsr m t (ServicePlatformSettleDispatchBody.body rd txt path ret)
  have last := caller lsr (ServicePlatformSettleDispatchStep.leave snapshot t z)
  have first := trans en body
  exact @ServicePlatformSettleDispatchRun.trans lsr m (5+(k+1)) 3 (atPC t x 0x100310)
    (atPC t (exec1 .ret z) 0x100326) (atPC t (reload service z) (nextPC service z)) first last

namespace Sent
variable (s : Sent lsr m x t j i y v z r f g)
include s

theorem price : ServicePlatformSettle.count j i f g + (5 + (work i + 1) + 3) = count j f g := by
  unfold ServicePlatformSettle.count count ServicePlatformHandler.count work
  rw [s.settled.price.1]
  split <;> omega

theorem path : run lsr m (count j f g) (start x) = some (atPC t (output z) (dest i)) := by
  obtain ⟨_,_,_,p,_⟩ := s.settled.calls
  have tr := s.settled.trace
  have suffix := dispatch lsr t tr.ready.text (ServicePlatformSettleReady.ready tr p)
    (ServicePlatformSettleDispatchText.text tr p) s.branch s.ret
  rw [s.next] at suffix
  rw [← s.price]
  have prefixRun := extend s.settled.path
  exact @ServicePlatformSettleDispatchRun.trans lsr m (ServicePlatformSettle.count j i f g) (5+(work i+1)+3)
    (start x) (atPC t (args (result i v)) 0x100310) (atPC t (output z) (dest i)) prefixRun suffix

theorem exact (k : Nat) : (∃ w, run lsr m k (start x) = some w ∧ w.pc = dest i) ↔ k = count j f g := by
  apply ServicePlatformHandlerStop.exactAt (step lsr m) (dest i) _ s.path rfl k
  intro a h
  exact ServicePlatformSettleDispatchRun.stop lsr m a (by rw [h]; cases i <;> decide)

theorem clear (k : Nat) (lt : k < 1024) : (output z).m.mem (8*Sys.KBootQuota.data i + 8*k) = 0 := by
  obtain ⟨_,_,_,p,_⟩ := s.settled.calls
  exact (ServicePlatformSettleDispatchLedger.data s.frame i k lt).trans
    (ServicePlatformSettleFrame.clear s.settled.trace p k lt)

end Sent

#print axioms send
#print axioms Sent.price
#print axioms Sent.path
#print axioms Sent.exact
#print axioms Sent.clear
end FormLang.Architecture.ServicePlatformSettleDispatch
