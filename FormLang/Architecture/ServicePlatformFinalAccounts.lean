import FormLang.Architecture.ServicePlatformExitTail
import FormLang.Architecture.ServicePlatformExitLifecycle

/-! Sequential quota ABI projections. The reset endpoints supply the real
scan and route observations. B's ledger comes from A's finish, not from
B's machine frame. No intervening physical quota execution is asserted. -/
namespace FormLang.Architecture.ServicePlatformFinalAccounts
open Backend.X64 Sys Sys.KBootQuota ServiceLifecycle
open Backend.X64ShippedAccept (staged)
open ServicePlatformInitReset (ledger)
open ServicePlatformExitReport (entry)
open BootSerialReturn (S)
open Quota.Low (Entry Effect seed reenter)

def Hook (i : Bool) (y : XSt) (r m n : Nat → Nat) : Prop :=
  ∃ w f z, Reset r m (data i) 1024 w ∧
    Effect staged i .finish (seed (select w i) i) f n 1 ∧
    Effect staged i .reserve (reenter i f) z n 0 ∧
    endService y.m.mem (y.r 3) f z = some i

def Closed (t : S) (yA u yB : XSt) (r : Nat → Nat) : Prop :=
  XSteps Scrub.reset 0 (entry t) 28 yA 11283 ∧
  XSteps Scrub.reset 0 u 28 yB 11283 ∧ Scrub.Low.Result .b u yB ∧
  ∃ a b, Hook false yA r (ledger (entry t)) a ∧ Hook true yB r a b ∧
    ∀ i, Held b i 1 true ∧ BootQuotaChain.NoReplay b i

private theorem second {m i} {y : XSt} (r : Nat → Nat) (live : Held m i 1 false)
    (fits : Quota.Low.Fits m) (ok : route y.m.mem (y.r 3) = some i) :
    ∃ n, Hook i y r m n ∧ Held n i 1 true ∧ Same (!i) m n := by
  have cert := Backend.X64ShippedPaired.staged_paired
  obtain ⟨n,ret,done,peer,_⟩ := KBootQuota.retire r live
  obtain ⟨w,reset,pair⟩ := Quota.Low.retire cert ret
  have ⟨_,_,_,eq⟩ := reset
  have entry : Entry (seed (select w i) i) (select w i) i := by
    apply Quota.Low.witness
    · intro j hj
      rw [select,Isa.upd]; split
      · cases i <;> decide
      rw [eq]; split
      · decide
      exact fits _ hj
    · have off : saved i ≠ base + Kernel.CUR ∧ saved i < data i := by cases i <;> decide
      rw [select,Isa.upd,ite_eq_right off.1,eq,ite_eq_right (by omega),live.1]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right live.2.1 1) (by decide)
  obtain ⟨f,z,u,finish,_,replay,_⟩ := pair _ entry
  obtain ⟨v,reset',call,_⟩ := ret
  obtain ⟨_,_,_,eq'⟩ := reset'
  have same : w = v := funext fun j => (eq j).trans (eq' j).symm
  rw [← same] at call
  have post := ServiceLifecycle.finish_post cert entry call finish
  refine ⟨n,⟨w,f,z,reset,?_,replay,?_⟩,done,peer⟩
  · obtain ⟨body,k,d,e,s,_⟩ := finish; exact ⟨body,k,d,e,s,post⟩
  · obtain ⟨_,_,_,_,_,reject⟩ := replay
    simp [ServiceLifecycle.endService,ok,ServiceLifecycle.guards_pass done post reject]

theorem close {x v m t yA z u yB} (a : ServicePlatformExitReset.Retired x v m t yA z)
    (path : XSteps Scrub.reset 0 u 28 yB 11283) (res : Scrub.Low.Result .b u yB)
    (route : ServiceLifecycle.route yB.m.mem (yB.r 3) = some true) (r : Nat → Nat) :
    Closed t yA u yB r := by
  obtain ⟨w,n,f,g,reset,finish,replay,ok,done,_,live,_⟩ := a.close r
  have fits : Quota.Low.Fits n := by
    obtain ⟨_,_,_,_,_,post⟩ := finish
    exact post.fits
  obtain ⟨b,hook,paid,peer⟩ := second (y := yB) r live fits route
  refine ⟨a.path,path,res,n,b,⟨w,f,g,reset,finish,replay,ok⟩,hook,?_⟩
  intro i
  have held : Held b i 1 true := by cases i; exact done.move peer; exact paid
  exact ⟨held,BootQuotaChain.noReplay held⟩

#print axioms close
end FormLang.Architecture.ServicePlatformFinalAccounts
