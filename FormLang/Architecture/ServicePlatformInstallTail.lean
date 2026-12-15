import FormLang.Architecture.ServicePlatformInstallCall

namespace FormLang.Architecture.ServicePlatformInstallTail
open ServicePlatformInstallStep ServicePlatformInstallMemory BootByteWalk
open ServicePlatformInstallDecode (Op decode)

private theorem atSetup {m : Bytes} (txt : Text m) (p : Nat)
    (range : 0x10007d ≤ p ∧ p < 0x1000c9) {op : Op}
    (h : decode (PairedImage.idtSetup.data.toList.drop (p - 0x10007d)) = some (op, 5)) :
    fetch m p = some (op, 5) := by
  rw [fetch, ite_eq_left range, txt.setup]
  exact h

theorem tail {m : Bytes} {s : State} (txt : Text m) (pc : s.pc = 0x100099)
    (di : s.di = 0x102200) (dx : s.dx = 0x8e00) (sp : s.sp = 0x10cf50)
    (ram : s.ram = entries m 32) :
    Path s {s with pc := 0x1000c1, ax := 16, dx := 0xee00, di := 0x102820, ram := installed m} 29 := by
  have e := text txt 32
  have t : Text (timer m) := keep e (by decide : 0x102000 ≤ 0x102200)
  have f : Text (first m) := keep t (by decide : 0x102000 ≤ 0x102800)
  have ops := (ServicePlatformInstallDecode.setup []).2.2.2.2.2.2.2
  rw [List.append_nil] at ops
  obtain ⟨ax₀, call₀, dest, ax₁, flags, call₁, ax₂, call₂, _⟩ := ops
  cases s
  simp only at pc di dx sp ram
  subst_vars
  refine .step (atSetup e 0x100099 (by decide) ax₀) ?_
  refine Path.trans (k := 20) (ServicePlatformInstallCall.call e
    (atSetup e 0x10009e (by decide) call₀) rfl
    (by decide : 0x102000 ≤ 0x102200) (by decide : 0x102200 < 0x102820) rfl
    (by decide : 0x100223 < 2^32)) ?_
  refine .step (atSetup t 0x1000a3 (by decide) dest) ?_
  refine .step (atSetup t 0x1000a8 (by decide) ax₁) ?_
  refine .step (atSetup t 0x1000ad (by decide) flags) ?_
  refine Path.trans (k := 9) (ServicePlatformInstallCall.call t
    (atSetup t 0x1000b2 (by decide) call₁) rfl
    (by decide : 0x102000 ≤ 0x102800) (by decide : 0x102800 < 0x102820) rfl
    (by decide : 0x100229 < 2^32)) ?_
  refine .step (atSetup f 0x1000b7 (by decide) ax₂) ?_
  refine Path.trans (k := 0) (ServicePlatformInstallCall.call f (atSetup f 0x1000bc (by decide) call₂)
    rfl
    (by decide : 0x102000 ≤ 0x102810) (by decide : 0x102810 < 0x102820) rfl
    (by decide : 0x100232 < 2^32)) ?_
  simp only [act, ServicePlatformInstallCall.back, installed, first, timer, Nat.reduceAdd,
    Nat.reduceDiv]
  exact .refl _

#print axioms tail
end FormLang.Architecture.ServicePlatformInstallTail
