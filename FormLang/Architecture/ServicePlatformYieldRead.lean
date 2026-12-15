import FormLang.Architecture.ServicePlatformFirstResume

/-! On a checked low identity path, all bytes of a nonempty block set the
same three accessed bits. Apply those writes once, even on a previously
unmarked root. Outside the checked domain fall back to ordered fresh walks. -/
namespace FormLang.Architecture.ServicePlatformYieldRead
open BootByteWalk ServicePlatformStepRead Sys.KBootPages ServiceSupervisor

private def hit (t : Tenant) (m : Bytes) (l : Nat) : Bool :=
  let e := word m (root t * 4096 + 4096*l)
  let v := expected t l 0
  e / 128 == v / 128 && e % 32 == v % 32

private def Low (t : Tenant) (m : Bytes) := ∀ l, l < 3 →
  X86.Ni.Same (word m (root t * 4096 + 4096*l)) (expected t l 0)

private theorem next {t m} (tab : Low t m) : Low t (postRam m t) := by
  intro l hl
  have h := ServicePlatformAccess.same m 0 3 (root t) true true false (root t+l) 0 (by decide)
  rw [walk_same t 0 (by decide) tab,
    show (root t + l)*4096 + 8*0 = root t*4096 + 4096*l by omega] at h
  exact h.trans (tab l hl)

private theorem identical {t : Tenant} {m : Bytes} (tab : Low t m)
    (pc n : Nat) (span : pc+n ≤ 0x103000) :
    gather t pc m n = some (ServiceLoader.block m pc n, afterReads t m n) := by
  induction n generalizing m pc with
  | zero => simp [gather, ServiceLoader.block, afterReads]
  | succ n ih =>
    have one : read t pc m = some (m pc,postRam m t) := by
      rw [ServicePlatformStepRead.read, walk_same t pc (by omega) tab]
      change some (postRam m t (pc/4096*4096 + pc%4096),postRam m t) = _
      rw [show pc/4096*4096 + pc%4096 = pc by omega, ServicePlatformAccess.text _ _ _ (by omega)]
    have tail := ih (next tab) (pc+1) (by omega)
    have block : ServiceLoader.block m pc (n+1) =
        m pc :: ServiceLoader.block (postRam m t) (pc+1) n := by
      simp only [ServiceLoader.block, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
      apply congrArg (List.cons (m pc))
      apply congrArg (@List.ofFn UInt8 n)
      funext i
      rw [ServicePlatformAccess.text _ _ _ (by omega),show pc+1+i.val = pc+(i.val+1) by omega]
    simp [gather, one, tail, block, afterReads]

/-- This guard depends only on the selected low path, not the other root. -/
def block (t : Tenant) (pc n : Nat) (m : Bytes) (bs : ByteArray) : Option (ByteArray × Bytes) :=
  if pc+n ≤ 0x103000 ∧ hit t m 0 ∧ hit t m 1 ∧ hit t m 2 then do
    let code : ByteArray := ⟨(ServiceLoader.block m pc n).toArray⟩
    guard (code == bs)
    return (code, if n = 0 then m else postRam m t)
  else ServicePlatformFirstResume.pull t pc n m bs

theorem exact_block (t : Tenant) (pc n : Nat) (m : Bytes) (bs : ByteArray) :
    block t pc n m bs = ServicePlatformFirstResume.pull t pc n m bs := by
  unfold block
  split
  · next h =>
    obtain ⟨span,h0,h1,h2⟩ := h
    have tab : Low t m := by
      intro l hl
      have ok : hit t m l = true := by
        have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
      simpa only [hit, Bool.and_eq_true, beq_iff_eq, X86.Ni.Same] using ok
    have effect : afterReads t m n = if n = 0 then m else postRam m t := by
      cases n with
      | zero => rfl
      | succ k => exact ServicePlatformStepMarks.repeated t m k
    simp only [ServicePlatformFirstResume.pull, identical tab pc n span, effect, Option.bind_eq_bind,
      Option.bind_some]
  · rfl

def pull := block .a

theorem exact_read (pc n : Nat) (m : Bytes) (bs : ByteArray) :
    pull pc n m bs = ServicePlatformFirstResume.pull .a pc n m bs :=
  exact_block .a pc n m bs

end FormLang.Architecture.ServicePlatformYieldRead
