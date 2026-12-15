import FormLang.Architecture.ServicePlatformExitReport
import FormLang.Architecture.ServicePlatformExitLedger
import FormLang.Architecture.ServicePlatformExitClean
import FormLang.Architecture.ServicePlatformExitLifecycle
import FormLang.Architecture.ServicePlatformExitPeer
import FormLang.Architecture.ServicePlatformExitSelect

/-! Retire A after its own serial return. The reset and dispatcher below
use the actual word memory. As in ServiceAccounts, the two quota bodies
use their specified ledger ABI, not an interleaved machine execution. -/
namespace FormLang.Architecture.ServicePlatformExitReset
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Sys.KBootQuota
open BootCallSite (service reload nextPC)
open ServicePlatformInitBytes (byte)
open ServicePlatformInitReset (ledger)
open ServicePlatformExitReport (entry Report)
open ServicePlatformExitSample (Sample)
open ServicePlatformExitSafe (Safe)
open BootSerialReturn (S)

/-- The scan reads the actual cleared arena. The reserve replay is refused
in the same ledger that accepted finish, with B's admission intact. -/
def Closed (u y : XSt) (r : Nat → Nat) :=
  ∃ w n f z, Reset r (ledger u) (data false) 1024 w ∧
    Quota.Low.Effect staged false .finish (Quota.Low.seed (select w false) false) f n 1 ∧
    Quota.Low.Effect staged false .reserve (Quota.Low.reenter false f) z n 0 ∧
    ServiceLifecycle.endService y.m.mem (y.r 3) f z = some false ∧ Held n false 1 true ∧
    Same true (ledger u) n ∧ Held n true 1 false ∧ BootQuotaChain.NoReplay n false

def output (z : XSt) := reload service z

structure Retired (x v : XSt) (m : Bytes) (t : S) (y z : XSt) : Prop where
  same : ∀ i, Same i (ledger x) (ledger (entry t))
  paid : ∀ i, Held (ledger (entry t)) i 1 false
  path : XSteps Scrub.reset 0 (entry t) 28 y 11283
  ret : fetchX Scrub.reset 28 = some .ret
  effect : Scrub.Low.Result .a (entry t) y
  route : ServiceLifecycle.route y.m.mem (y.r 3) = some false
  close : ∀ r, Closed (entry t) y r
  branch : ServiceDispatch.Branch false y z 22
  ra : z.m.mem (z.r RSP) = 0x100326
  root : (output z).m.cr3 = y.m.cr3
  selected : (output z).r 0 = 0x113000
  next : nextPC service z = service.resumePC
  dead : (output z).m.mem 0x109000 = 0
  words : ∀ j, j < 1024 → (output z).m.mem (0x107000 + 8*j) = 0
  clean : ∀ a, Sys.KBootPages.privateByte .a a → byte (output z) a = 0
  unchanged : ∀ a, Sys.KBootPages.privateByte .b a → byte (output z) a = m a
  peer : ∀ a, Sys.KBootPages.privateByte .b a → byte (output z) a = ServicePlatformShim.memory v a
  saved : ∀ j, j < 22 → (output z).m.mem (BootInterrupt.frame true + 8*j) =
    word (byte v) (BootInterrupt.frame true + 8*j)
  outside : ∀ a, (a < 0x10cf18 ∨ 0x10cf50 ≤ a) → a ≠ 0x109000 → a ≠ 0x101130 →
    (output z).m.mem a = y.m.mem a

variable {x v irq : XSt} {m : Bytes} {B n : Nat} {lsr : Nat → Nat} {t : S}

theorem retire (fit : Quota.Low.Fits (ledger x)) (s : Safe x v m) (slot : word m 0x113000 = 0x113000)
    (mem : irq.m.mem = word m) (a : Sample irq) (r : Report lsr B m irq t n) :
    ∃ y z, Retired x v m t y z := by
  have rd := r.ready
  obtain ⟨fits,paid,same⟩ := ServicePlatformExitLedger.paid s fit mem rd
  obtain ⟨y,path,ret,eff⟩ := Scrub.Low.wrapped r.call
  have atCall := ServiceDispatch.ready a.incoming rd eff
  obtain ⟨z,k,br⟩ := ServiceDispatch.execute Backend.X64ShippedPaired.staged_paired atCall
  have live : irq.m.mem 0x113000 = 0x113000 := (congrFun mem _).trans slot
  have chosen := ServicePlatformExitPeer.selected rd eff br live
  have peer : y.m.mem 0x113000 = 0x113000 := br.selected.symm.trans chosen.1
  obtain ⟨rfl,ra,root,outside⟩ := ServicePlatformExitSelect.terminal atCall br peer
  have clean := ServicePlatformExitClean.clean mem rd eff br
  refine ⟨y,z,same,paid,path,ret,eff,(ServiceLifecycle.routed (i := false) eff rd.df rd.job r.ptr).2,
    ?_,br,ra,root,chosen.1,chosen.2.1,chosen.2.2,ServicePlatformExitClean.words eff br,clean.1,clean.2,
    fun j hj => (clean.2 j hj).trans (s.peer j hj),
    ServicePlatformExitBranch.saved s mem a.incoming rd eff br,outside⟩
  intro scratch
  obtain ⟨w,u,f,g,reset,fin,again,ok,done,other,no⟩ := ServicePlatformExitLifecycle.close scratch
    r.call rd.df rd.job r.ptr (paid false) fits path
  exact ⟨w,u,f,g,reset,fin,again,ok,done,other,ServicePlatformExitLifecycle.peer (paid true) other,no⟩

#print axioms retire
end FormLang.Architecture.ServicePlatformExitReset
