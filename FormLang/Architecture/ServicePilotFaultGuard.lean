import FormLang.Architecture.ServicePilotFetchResidue
import FormLang.Architecture.ServicePilotWitnessElf

namespace FormLang.Architecture.ServicePilotFaultGuard
open X86 ServicePilotFetchResidue
open ServicePilotWitnessElf (pilot)

/-- Only the guard VPN must be absent, including under the global tag. -/
def Empty (s : X86.MSt) := ∀ tag, s.tlb tag 0x202 = none

private theorem noUserLeaf {s : MSt} {v : Nat} (ready : BootCacheWalk.Ready pilot .a s)
    (page : vpn v = 0x202) {L : Leaf} (walk : (walkFrom s v).1 = some L) : L.u = false := by
  have index : idx v 0 = 2 := by
    change vpn v % 512 = 2
    rw [page]
  cases user : L.u with
  | false => rfl
  | true =>
    have target := (BootCacheWalk.walkFrom_image ready.live ready.psc v L walk user).target
    rw [index] at target
    rcases target with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

/-- Translation results only, without assumptions about trap delivery. -/
theorem denied {s : X86.MSt} {v : Nat} (ready : BootCacheWalk.Ready pilot .a s)
    (cold : Empty s) (lo : 0x202000 ≤ v) (hi : v < 0x203000) :
    (∀ wr, (X86.xlate s v wr).1 = none) ∧ (ServicePilotFetchResidue.fetchStep s v).1 = none := by
  have page : vpn v = 0x202 := by unfold vpn; omega
  have miss : look s.tlb (pcid s) (vpn v) = none := by simp [look, page, cold _]
  have low : ¬ KBASE ≤ v := Nat.not_le.mpr (Nat.lt_trans hi (by decide))
  simp only [xlate, hitOk, fetchStep, xfetch, low, ite_false, miss, Bool.false_eq_true, xmiss, fmiss]
  cases walk : (walkFrom s v).1 with
  | none => simp
  | some L => simp [allowed, fetchAllowed, ready.user, noUserLeaf ready page walk]

end FormLang.Architecture.ServicePilotFaultGuard
