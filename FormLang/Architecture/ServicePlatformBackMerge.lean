import FormLang.Architecture.ServicePlatformSecond

namespace FormLang.Architecture.ServicePlatformBackMerge
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformSecond (Delivered)
open ServicePlatformYieldDispatch (Dispatched)

variable {ram : Bytes} {x : XSt} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {B : Nat} {lsr : Nat → Nat}
  {o : Output} {e : Event} {w : XSt} {q : Output} {d : Event} {v : XSt}
  {p : ServiceRun.Pair staged B lsr}

/-- B's dispatch preserves A's whole frame, including vector and error. -/
theorem saved (r : Delivered ram x scratch gf retire p o e w q d)
    (s : Dispatched q d v true) :
    ∀ j, j < 22 → word (byte v) (0x10cf50+8*j) = word (byte w) (0x10cf50+8*j) := by
  intro j hj
  refine Eq.trans ?_ (r.saved j hj)
  apply ServicePlatformYieldState.agree
  intro a lo hi
  apply s.untouched
  have bounds : 0x10d000 ≤ BootWrapped.stack true - 48 ∧ 0x10d000 ≤ BootPair.token true := by decide
  exact ⟨.inl (by omega), .inl (by omega), .inr (by omega)⟩

private theorem reg (r : Delivered ram x scratch gf retire p o e w q d)
    (a : Nat) (ha : a ∈ BootInterrupt.regs) : (d.kernel q.cpu).r a = q.user.gpr a := by
  have ne : a ≠ RSP := fun eq => (show RSP ∉ BootInterrupt.regs by decide) (eq ▸ ha)
  have eq := congrFun r.normal.regs a
  change _ = X86.upd q.user.gpr RSP (BootInterrupt.frame true + 120) a at eq
  rw [X86.upd,ite_eq_right ne] at eq
  exact eq

theorem merge {o' e' w' q' d' v' dev}
    (r : Delivered ram x scratch gf retire p o e w q d) (s : Dispatched q d v true)
    (r' : Delivered ram x scratch gf retire p o' e' w' q' d') (s' : Dispatched q' d' v' true)
    (same : d.ram = ServicePlatformDma.merge d'.ram dev) :
    byte v = ServicePlatformDma.merge (byte v') dev := by
  refine ServicePlatformYieldImage.merge_at true s.image s'.image ?_ same
  intro a ha
  rw [reg r a ha, reg r' a ha, r.resumed.returned.first.regs _ ha,
    r'.resumed.returned.first.regs _ ha]

#print axioms saved
#print axioms merge
end FormLang.Architecture.ServicePlatformBackMerge
