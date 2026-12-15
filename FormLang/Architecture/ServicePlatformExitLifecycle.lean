import FormLang.Architecture.ServicePlatformExitSafe

namespace FormLang.Architecture.ServicePlatformExitLifecycle
open Backend.X64 Sys.KBootQuota BootPair ServiceLifecycle
open ServicePlatformInitReset (ledger)
open Backend.X64ShippedAccept (staged)

/-- Retire either service using the terminal state of the supplied reset trace. -/
theorem close_at {x y : XSt} (i : Bool) (r : Nat → Nat) (call : Scrub.Low.Call (Sys.KBootQuota.job i) x)
    (df : x.df = false) (rbx : x.r 3 = BootPair.token i)
    (ptr : x.m.mem (BootPair.token i + 24) = 8*data i)
    (live : Held (ledger x) i 1 false) (fits : Quota.Low.Fits (ledger x))
    (path : XSteps Scrub.reset 0 x 28 y 11283) :
    ∃ w n f z, Reset r (ledger x) (data i) 1024 w ∧
      Quota.Low.Effect staged i .finish (Quota.Low.seed (select w i) i) f n 1 ∧
      Quota.Low.Effect staged i .reserve (Quota.Low.reenter i f) z n 0 ∧
      endService y.m.mem (y.r 3) f z = some i ∧ Held n i 1 true ∧
      Same (!i) (ledger x) n ∧ BootQuotaChain.NoReplay n i := by
  obtain ⟨t,w,n,f,z,run,result⟩ := ServiceLifecycle.run (i := i)
    Backend.X64ShippedPaired.staged_paired r call df rbx ptr live fits
  obtain ⟨_,_,stop,_⟩ := Scrub.Low.wrapped call
  obtain rfl := (ret_det stop path run).1
  exact ⟨w,n,f,z,result⟩

/-- Retire A using the terminal state of the supplied reset trace. -/
theorem close {x y : XSt} (r : Nat → Nat) (call : Scrub.Low.Call .a x)
    (df : x.df = false) (rbx : x.r 3 = BootPair.token false)
    (ptr : x.m.mem (BootPair.token false + 24) = 8*data false)
    (live : Held (ledger x) false 1 false) (fits : Quota.Low.Fits (ledger x))
    (path : XSteps Scrub.reset 0 x 28 y 11283) :
    ∃ w n f z, Reset r (ledger x) (data false) 1024 w ∧
      Quota.Low.Effect staged false .finish (Quota.Low.seed (select w false) false) f n 1 ∧
      Quota.Low.Effect staged false .reserve (Quota.Low.reenter false f) z n 0 ∧
      endService y.m.mem (y.r 3) f z = some false ∧ Held n false 1 true ∧
      Same true (ledger x) n ∧ BootQuotaChain.NoReplay n false :=
  close_at false r call df rbx ptr live fits path

theorem peer {x : XSt} {n : Nat → Nat} (livePeer : Held (ledger x) true 1 false)
    (same : Same true (ledger x) n) : Held n true 1 false :=
  livePeer.move same

#print axioms close_at
#print axioms close
#print axioms peer
end FormLang.Architecture.ServicePlatformExitLifecycle
