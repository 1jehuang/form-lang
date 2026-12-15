import FormLang.Architecture.ServicePlatformHandlerStop
import FormLang.Architecture.ServicePlatformSettleWarm
import FormLang.Architecture.ServicePlatformSettleLedger
import FormLang.Architecture.ServicePlatformSettleEvent
import FormLang.Architecture.ServicePlatformSettleSurvive

/-! The quota caller starts on the state returned by the actual reset RET.
The six surviving register widths follow from the wrapper and reset runs.
No independent seed, ledger replacement or register initialization. -/
namespace FormLang.Architecture.ServicePlatformSettleStart
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootQuota (Held)
open ServicePlatformInitABI (back)
open ServicePlatformInitReset (ledger)
open ServicePlatformExitReport (entry)
open ServicePlatformSettleWarm (All)
open BootSerialReturn (S)
open ServicePlatformHandler (count returned)

structure AtRet (m : Bytes) (i : Bool) (x : XSt) : Prop where
  text : ServicePlatformYieldText.Text m
  job : x.r 3 = BootPair.token i
  df : x.df = false
  sp : x.r RSP = Scrub.Low.stack (ServiceHandoff.jobId i) + 8
  base : x.m.mem (BootPair.token i + 24) = 8 * Sys.KBootQuota.data i
  outer : x.m.mem (x.r RSP + 8) = 0x100307
  hot : All x
  clear : ∀ k, k < 1024 → x.m.mem (8*Sys.KBootQuota.data i + 8*k) = 0
  words : ∀ r ∈ [5,8,9,10,11,12], x.r r < 2^64
  fits : Quota.Low.Fits (ledger x)
  paid : Held (ledger x) i 1 false

/-- This record names the same normalized IRQ, log and pre-RET reset CPU
for replay, every cut, and settlement. The oracle starts at the local row. -/
structure Trace (lsr : Nat → Nat) (m : Bytes) (x : XSt) (t : S) (n : Nat) (i : Bool) (y : XSt) : Prop where
  route : ServicePlatformRoute.Routed lsr m x t n i
  reset : ServicePlatformExitCuts.Input i m x (entry t) y
  ready : AtRet m i (back y)

variable {lsr : Nat → Nat} {m : Bytes} {x y : XSt} {t : S} {n : Nat} {i : Bool}

theorem Trace.run (tr : Trace lsr m x t n i y) :
    ServicePlatformHandlerStep.run lsr m (count n) (ServicePlatformFrontStep.start x) =
      some (returned t y) := ServicePlatformHandler.execute tr.route tr.reset

theorem Trace.exact (tr : Trace lsr m x t n i y) (j : Nat) :
    (∃ w, ServicePlatformHandlerStep.run lsr m j (ServicePlatformFrontStep.start x) = some w ∧
      w.pc = 0x100521) ↔ j = count n := ServicePlatformHandlerStop.exact tr.run rfl j

theorem trace (p : ServicePlatformRoute.Routed lsr m x t n i)
    (h : ServicePlatformExitCuts.Input i m x (entry t) y)
    (txt : ServicePlatformYieldText.Text m) (s : ServicePlatformExitSample.Sample x i)
    (hot : All x) (small : ∀ r ∈ [5,8,9,12], x.r r < 2^64)
    (fits : Quota.Low.Fits (ledger (entry t))) (live : Held (ledger (entry t)) i 1 false) :
    Trace lsr m x t n i y := by
  obtain ⟨job,df,sp,base,outer,stable⟩ := ServicePlatformSettleInput.ready s h
  obtain ⟨fit,paid⟩ := ServicePlatformSettleLedger.paid h fits live
  refine ⟨p,h,txt,job,df,sp,base,outer,hot.move stable,
    ServicePlatformSettleInput.clear h,?_,fit,paid⟩
  have bounded := Scrub.Low.survivor h.call h.path (fun r hr => by
    rw [ServicePlatformSettleSurvive.regs p r hr]
    exact small r hr)
  intro r hr
  have ne : r ≠ RSP := by simp at hr; unfold RSP; omega
  change (X86.upd y.m.reg RSP (y.r RSP+8)) r < _
  rw [X86.upd,ite_eq_right ne]
  exact bounded r hr

#print axioms Trace.run
#print axioms Trace.exact
#print axioms trace
end FormLang.Architecture.ServicePlatformSettleStart
