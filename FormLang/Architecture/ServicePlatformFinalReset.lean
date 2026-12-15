import FormLang.Architecture.ServicePlatformFinalLedger
import FormLang.Architecture.ServicePlatformFinalSelect
import FormLang.Architecture.ServicePlatformExitReplay

namespace FormLang.Architecture.ServicePlatformFinalReset
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootQuota
open BootCallSite (service nextPC)
open ServicePlatformInitBytes (byte)
open ServicePlatformInitReset (ledger)
open ServicePlatformExitReport (entry Report)
open ServicePlatformExitSample (Sample)
open ServicePlatformFinalSafe (Safe)
open BootSerialReturn (S)

open ServicePlatformExitReset (output)
open ServiceLoaderTrace (QuotaKey)

def Closed (u y : XSt) (r : Nat → Nat) :=
  ∃ w n f z, Reset r (ledger u) (data true) 1024 w ∧
    Quota.Low.Effect staged true .finish (Quota.Low.seed (select w true) true) f n 1 ∧
    Quota.Low.Effect staged true .reserve (Quota.Low.reenter true f) z n 0 ∧
    ServiceLifecycle.endService y.m.mem (y.r 3) f z = some true ∧ Held n true 1 true ∧
    Same false (ledger u) n ∧ BootQuotaChain.NoReplay n true

/-- B finishes with no runnable peer and both private arenas cleared. -/
structure Retired (zr : XSt) (a : ServicePlatformIntRun.Event) (m : Bytes) (t : S) (y z : XSt) : Prop where
  paid : Held (ledger (entry t)) true 1 false
  accounts : ∀ j, QuotaKey (8*j) → ledger (entry t) j = ServicePlatformIntQuota.view m j
  path : XSteps Scrub.reset 0 (entry t) 28 y 11283
  ret : fetchX Scrub.reset 28 = some .ret
  effect : Scrub.Low.Result .b (entry t) y
  route : ServiceLifecycle.route y.m.mem (y.r 3) = some true
  close : ∀ r, Closed (entry t) y r
  branch : ServiceDispatch.Branch true y z 21
  ra : z.m.mem (z.r RSP) = 0x100326
  root : (output z).m.cr3 = y.m.cr3
  selected : (output z).r 0 = 0
  next : nextPC service z = service.donePC
  dead : (output z).m.mem 0x109000 = 0 ∧ (output z).m.mem 0x113000 = 0
  words : ∀ j, j < 1024 → (output z).m.mem (0x111000 + 8*j) = 0
  both : ∀ i j, Sys.KBootPages.privateByte i j → byte (output z) j = 0
  outside : ∀ j, (j < 0x116f18 ∨ 0x116f50 ≤ j) → j ≠ 0x113000 → j ≠ 0x101130 →
    (output z).m.mem j = y.m.mem j

theorem retire {zr : XSt} {a : ServicePlatformIntRun.Event} {m : Bytes} {irq : XSt}
    {lsr : Nat → Nat} {B : Nat} {t : S} {n : Nat} (s : Safe zr a m)
    (mem : irq.m.mem = word m) (sample : Sample irq true) (r : Report lsr B m irq t n true) :
    ∃ y z, Retired zr a m t y z := by
  have rd := r.ready
  obtain ⟨fits,paid,accounts⟩ := ServicePlatformFinalLedger.paid s mem rd
  obtain ⟨y,path,ret,eff⟩ := Scrub.Low.wrapped r.call
  have atCall := ServiceDispatch.ready sample.incoming rd eff
  obtain ⟨z,k,br⟩ := ServiceDispatch.execute Backend.X64ShippedPaired.staged_paired atCall
  obtain ⟨peer,selected,next,dead⟩ := ServicePlatformFinalSelect.halted rd eff br
    ((congrFun mem _).trans s.dead)
  obtain ⟨rfl,ra,root,outside⟩ := ServicePlatformExitSelect.halted atCall br peer
  refine ⟨y,z,paid,accounts,path,ret,eff,(ServiceLifecycle.routed (i := true) eff rd.df rd.job r.ptr).2,
    fun scratch => ServicePlatformExitLifecycle.close_at true scratch r.call rd.df rd.job r.ptr paid fits path,
    br,ra,root,selected,next,dead,ServicePlatformExitClean.words_at true eff br,?_,outside⟩
  have clean := ServicePlatformExitClean.clean_at true mem rd eff br
  intro i j hj
  cases i with
  | a => exact (clean.2 j hj).trans (s.wiped j hj)
  | b => exact clean.1 j hj

#print axioms retire
end FormLang.Architecture.ServicePlatformFinalReset
