import FormLang.Architecture.ServicePlatformReplayTerminal
import FormLang.Architecture.ServicePlatformBoot

/-! One remaining instruction count through both live dispatch decisions. -/
namespace FormLang.Architecture.ServicePlatformOnlineRows
open Hardware
open BootSerialReturn (S)
open ServicePlatformBootRun (World Valid)
open ServicePlatformFinalRun (End)
open ServicePlatformReplayWindows (shareResetB)

/-- Up to A's paid handler: installation, startup, the first three switches,
all A user code and B's voluntary entry. -/
private def startCost := ServicePlatformBoot.install + 782 + (30 + 28 + 28) +
  ServicePlatformBoot.user 60 + (1 + ServicePlatformNormalize.cost false + 80)

/-- The last switch and the remaining B user code, without its earlier yield. -/
private def backCost := 28 +
  (ServicePlatformBoot.user 62 - (1 + ServicePlatformNormalize.cost false + 80))

private theorem fixed : startCost + backCost = 1671 := rfl

private def debit (fuel bill : Nat) : Option Nat :=
  if bill ≤ fuel then some (fuel - bill) else none

private theorem debit_iff {fuel bill left : Nat} :
    debit fuel bill = some left ↔ fuel = bill + left := by
  unfold debit
  split
  · rw [Option.some.injEq]
    omega
  · constructor
    · intro h; contradiction
    · omega

def rows (w : World) (ip fuel : Nat) : Option (End × Nat) := do
  let aFuel ← debit fuel startCost
  let (x,a,rs) ← ServicePlatformReplayTerminal.initial w.start.1 w.scratch w.gf w.s w.last w.t 60 ip
  let first ← ServicePlatformReplayPaid.untilPC w.lsr false a.ram (ServicePlatformExitGate.handler x a) aFuel
  let bFuel ← debit first.2 backCost
  let (y,e) ← ServicePlatformReplayJob.again (shareResetB first.1.x true).val w.scratch w.gf 62
  let second ← ServicePlatformReplayPaid.untilPC (fun q => w.lsr (first.1.reads + q)) true e.ram
    (ServicePlatformFinalGate.handler y e) bFuel
  return (⟨first.1,second.1,second.1.x,rs⟩,second.2)

theorem exact {w ip fuel r left} : rows w ip fuel = some (r,left) ↔
    ∃ n l, ServicePlatformReplayTerminal.paid w.start.1 w.scratch w.gf w.lsr w.s w.last w.t
      60 n 62 l ip = some r ∧ fuel = 1671 + (n+l) + left := by
  simp only [rows, ServicePlatformReplayTerminal.paid, ServicePlatformReplayPaid.until_eq,
    ServicePlatformReplayPaid.exact, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, debit_iff]
  have h := fixed
  constructor
  · rintro ⟨a,ha,⟨x,v,rs⟩,fire,⟨one,b⟩,payA,c,hc,⟨y,e⟩,again,⟨two,d⟩,payB,hr,hl⟩
    obtain ⟨n,hn,pa⟩ := ServicePlatformOnlineDispatch.exact.mp payA
    obtain ⟨l,hl',pb⟩ := ServicePlatformOnlineDispatch.exact.mp payB
    refine ⟨n,l,⟨_,fire,one,pa,_,again,two,pb,hr⟩,?_⟩
    omega
  · rintro ⟨n,l,⟨⟨x,a,rs⟩,fire,one,pa,⟨y,e⟩,again,two,pb,hr⟩,bill⟩
    refine ⟨n+(backCost+(l+left)),by omega,_,fire,(one,backCost+(l+left)),?_,l+left,rfl,
      _,again,(two,left),?_,hr,rfl⟩
    · exact ServicePlatformOnlineDispatch.exact.mpr ⟨n,rfl,pa⟩
    · exact ServicePlatformOnlineDispatch.exact.mpr ⟨l,rfl,pb⟩

#print axioms exact
end FormLang.Architecture.ServicePlatformOnlineRows
