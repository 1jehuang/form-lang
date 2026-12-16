import FormLang.Architecture.ServiceResidentPrimeDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime
open Backend.X64 Scheduler
open Sys.KReady.X64 (addr base)
open Sys.Kernel (CUR TT rec)

private theorem pairs (x : XSt) (k : Nat) :
    cleared x.m.mem k = (clearMem x (2*k)).m.mem := by
  induction k with
  | zero => rw [cleared, Nat.mul_zero, clearMem_zero]
  | succ k ih =>
    rw [cleared, ih, Nat.mul_succ, clearMem_step, clearMem_step,
      show addr (2*k) = 0x600000+16*k by unfold addr base; omega,
      show addr (2*k+1) = 0x600008+16*k by unfold addr base; omega]
    rfl

private theorem links (x : XSt) (k : Nat) :
    linked x.m.mem k = (linkMem ((clearMem x 512).setM (addr CUR) (rec 15)) k).m.mem := by
  induction k with
  | zero => rw [linked, pairs, linkMem_zero]; rfl
  | succ k ih =>
    rw [linked, ih, linkMem_step,
      show addr (rec k + 3) = 0x600218+32*k by unfold addr base Sys.Kernel.rec TT; omega]
    rfl

theorem install (x : XSt) : linked x.m.mem 16 = (Scheduler.install x).m.mem :=
  links x 16

private theorem upd_same {m n : Mem} {a : Nat} (h : m a = n a) (b v : Nat) :
    X86.upd m b v a = X86.upd n b v a := by simp only [X86.upd, h]

theorem congr_gp {m n : Mem} (p : ∀ a, GP a → m a = n a) (a : Nat) (ha : GP a) :
    linked m 16 a = linked n 16 a := by
  have clear (k : Nat) : cleared m k a = cleared n k a := by
    induction k with
    | zero => exact p a ha
    | succ k ih => rw [cleared, cleared]; exact upd_same (upd_same ih _ _) _ _
  suffices ∀ k, linked m k a = linked n k a from this 16
  intro k
  induction k with
  | zero => rw [linked, linked]; exact upd_same (clear 256) _ _
  | succ k ih => rw [linked, linked]; exact upd_same ih _ _

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
