import FormLang.Architecture.BootNativeExecution

/-! In the sequential native driver, identity translations are required once,
not on each call. Neither data memory nor cache contents are frozen. -/
namespace FormLang.Architecture.BootNativeExecution
open BootPair Backend.X64 Backend.X64.Dispatch

structure Translation (t : XSt) : Prop where
  base : t.r 15 = 0
  slots : ∀ i w, Low.Hit t.m (8 * slot i) w
  dest : Low.Hit t.m (8 * result) true

/-- Both branches preserve the translation context of the actual evaluator. -/
theorem evaluate_preserved {t : XSt} (entry : Low.Entry t) :
    Low.Preserved t (evaluate t).1 := by
  obtain ⟨v, run, _, p⟩ := Low.run entry
  rw [← (evaluate_agrees run).1]
  exact p

private theorem setup_ready {t : XSt} (h : Translation t) (i keep : Bool) :
    Translation (setup t i keep) ∧ Low.Entry (setup t i keep) := by
  have arg := setup_abi t i keep
  have cur : (setup t i keep).r 7 = slot i := arg.1
  have peer : (setup t i keep).r 6 = slot (!i) := arg.2.1
  have dst : (setup t i keep).r 1 = result := arg.2.2.2
  refine ⟨⟨h.base, h.slots, h.dest⟩, h.base, ?_, ?_, ?_, ?_⟩
  · rw [peer, cur]; exact distinct i
  · rw [cur]; exact h.slots i true
  · rw [peer]; exact h.slots (!i) false
  · rw [dst]; exact h.dest

private theorem input_ready {initial : XSt} (h : Translation initial) (keep : Nat → Bool)
    (n : Nat) : Translation (input initial keep n) ∧ Low.Entry (input initial keep n) := by
  induction n with
  | zero => exact setup_ready h false (keep 0)
  | succ n ih =>
    have p := evaluate_preserved ih.2
    have out : Translation (output initial keep n) :=
      ⟨p.base.trans ih.1.base, fun i w => p.hit (ih.1.slots i w), p.hit ih.1.dest⟩
    exact setup_ready out (BootExecution.decode ((Low.view (output initial keep n)).mem result))
      (keep (n+1))

/-- Holds for every computed input, independently of whether the driver should
stop. The separate `Active` condition controls which calls may run. -/
theorem input_entry {initial : XSt} (h : Translation initial) (keep : Nat → Bool) (n : Nat) :
    Low.Entry (input initial keep n) := (input_ready h keep n).2

end FormLang.Architecture.BootNativeExecution
