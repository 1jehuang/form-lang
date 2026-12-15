import FormLang.Architecture.ServicePlatformFirstResume

/-! Repeated low supervisor reads need not allocate three nested memory
updates for every byte when all three A bits already hold. This shortcut
checks only the active low path. It agrees with ordered fresh walks even
on malformed RAM: outside its checked domain it uses those walks directly. -/
namespace FormLang.Architecture.ServicePlatformYieldRead
open BootByteWalk ServicePlatformStepRead Sys.KBootPages

private def hit (m : Bytes) (l : Nat) : Bool :=
  let a := root .a * 4096 + 4096*l
  let e := word m a
  let v := expected .a l 0
  e / 128 == v / 128 && e % 32 == v % 32 && X86.aBit (m a).toNat

private theorem fixed (m : Bytes) (a : Nat) (h : X86.aBit (m a).toNat = true) :
    access m a = m := by
  funext j
  by_cases e : j = a
  · subst j; simp [access,mark,X86.setA,h]
  · exact ite_eq_right e

private theorem identical {m : Bytes} (ok : ∀ l, l < 3 → hit m l = true)
    (pc n : Nat) (span : pc+n ≤ 0x103000) :
    gather .a pc m n = some (ServiceLoader.block m pc n, m) := by
  have tab (l : Nat) (hl : l < 3) :
      X86.Ni.Same (word m (root .a * 4096 + 4096*l)) (expected .a l 0) ∧
      X86.aBit (m (root .a * 4096 + 4096*l)).toNat = true := by
    simpa only [hit, Bool.and_eq_true, beq_iff_eq, X86.Ni.Same] using ok l hl
  have sat : ServiceSupervisor.postRam m .a = m := by
    change access (access (access m 0x103000) 0x104000) 0x105000 = m
    rw [fixed m 0x103000 (tab 0 (by decide)).2, fixed m 0x104000 (tab 1 (by decide)).2,
      fixed m 0x105000 (tab 2 (by decide)).2]
  induction n generalizing pc with
  | zero => simp [gather, ServiceLoader.block]
  | succ n ih =>
    have one : read .a pc m = some (m pc,m) := by
      rw [ServicePlatformStepRead.read, ServiceSupervisor.walk_same .a pc (by omega) (fun l hl => (tab l hl).1), sat]
      change some (m (pc/4096*4096 + pc%4096),m) = _
      rw [show pc/4096*4096 + pc%4096 = pc by omega]
    have tail := ih (pc+1) (by omega)
    have block : ServiceLoader.block m pc (n+1) = m pc :: ServiceLoader.block m (pc+1) n := by
      simp only [ServiceLoader.block, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
      simp [Nat.add_assoc,Nat.add_comm 1]
    simp [gather, one, tail, block]

def pull (pc n : Nat) (m : Bytes) (bs : ByteArray) : Option (ByteArray × Bytes) :=
  if pc+n ≤ 0x103000 ∧ hit m 0 ∧ hit m 1 ∧ hit m 2 then do
    let code : ByteArray := ⟨(ServiceLoader.block m pc n).toArray⟩
    guard (code == bs)
    return (code,m)
  else ServicePlatformFirstResume.pull .a pc n m bs

theorem exact_read (pc n : Nat) (m : Bytes) (bs : ByteArray) :
    pull pc n m bs = ServicePlatformFirstResume.pull .a pc n m bs := by
  unfold pull
  split
  · next h =>
    obtain ⟨span,h0,h1,h2⟩ := h
    have ok (l : Nat) (hl : l < 3) : hit m l = true := by
      have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    simp only [ServicePlatformFirstResume.pull, identical ok pc n span, Option.bind_eq_bind,
      Option.bind_some]
  · rfl

end FormLang.Architecture.ServicePlatformYieldRead
