import FormLang.Architecture.ServicePlatformStepMemory

namespace FormLang.Architecture.ServicePlatformFirstData
open Backend.X64 BootByteWalk ServicePlatformInitBytes

/-- Physical bytes preserved across the call, initialization and instruction walks. -/
def Kept (m ram : Bytes) : Prop := ∀ a,
  (0x101070 ≤ a ∧ a < 0x1010b0 ∧ (a < 0x10109a ∨ 0x1010a0 ≤ a)) ∨ (0x109000 ≤ a ∧ a < 0x10cf08) ∨
  (0x10cf50 ≤ a ∧ a < 0x10d000) ∨ (0x200000 ≤ a ∧ a < 0x200050) → m a = ram a

theorem kept {initial ram m z} (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) z)
    (ok : ServicePlatformStepMemory.Agrees m z) : Kept m ram := by
  intro a r
  refine (ok.outside a ?_).trans (readback ram z a ?_)
  · intro t l hl
    cases t <;> simp only [Sys.KBootPages.root] <;> omega
  · refine (f _ (by unfold ServicePlatformInitABI.Keep; omega)).trans ?_
    refine ((ServicePlatformInitWarm.ready h).frame _ (by omega)).trans ?_
    have eq : (ServicePlatformCall.after ram).m.mem (a - a % 8) =
        if a - a % 8 = 0x10cf48 then 0x10011b else word ram (a - a % 8) :=
      congrFun (ServicePlatformCall.issued h).mem _
    exact eq.trans (ite_eq_right (by omega))

theorem Kept.word {m ram} (h : Kept m ram) (a : Nat)
    (r : (0x101070 ≤ a ∧ a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) ∨ (0x109000 ≤ a ∧ a+8 ≤ 0x10cf08) ∨
      (0x10cf50 ≤ a ∧ a+8 ≤ 0x10d000)) : BootByteWalk.word m a = BootByteWalk.word ram a := by
  have interval (v n : Nat) (lo : a ≤ v) (hi : v+n ≤ a+8) :
      readLE m v n = readLE ram v n := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih => rw [readLE, readLE, h v (by omega), ih (v+1) (by omega) (by omega)]
  exact interval a 8 (Nat.le_refl _) (Nat.le_refl _)

def replace (z : XSt) (m : Bytes) := {z with m := {z.m with mem := BootByteWalk.word m}}

theorem Kept.frame {m ram} (h : Kept m ram) (z : XSt) :
    BootRestore.Retained false (replace z ram) (replace z m) := by
  intro k hk
  apply h.word (BootInterrupt.frame false + 8*k)
  rw [show BootInterrupt.frame false = 0x10cf50 by rfl]
  omega

theorem Kept.shim {m ram} (h : Kept m ram) :
    ServiceLoader.block m 0x200000 80 = ServiceLoader.block ram 0x200000 80 := by
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext j
  exact h _ (by omega)

end FormLang.Architecture.ServicePlatformFirstData
