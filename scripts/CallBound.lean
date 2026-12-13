import FormLang.Sys.CallBound

/-! Run `lake build FormLang.Sys.CallBound && lake env lean scripts/CallBound.lean`.
Test the public theorem against the original image, without the Checked API. -/
namespace FormLang.Sys.Call.Audit
open FormLang.Isa FormLang.Sys

/-- Specialize the generic dispatcher certificate to the stack interval. -/
theorem dispatch_fits {I : MSt → Prop} {bs : List Stmt} {s t : MSt} {c : Cost Res}
    (lo words : Nat) (run : BSteps 3 4 bs s t c) (halt : t.regs 3 = 0)
    (start : I s) (safe : ∀ v, I v → InStack lo (lo+words) v)
    (blocks : BlocksBounded I (InStack lo (lo+words)) 3 4 bs) :
    ∀ pc u d, Steps (compile (dispatch 3 4 bs)) 0 s pc u d →
      InStack lo (lo+words) u ∧ d ≤ c + brC :=
  run.bounded (by decide) (fun _ _ h => h) safe blocks start halt

#print axioms dispatch_fits

/-- Even one word less fails, including at n = 0. -/
theorem fits_iff (s : MSt) (words : Nat) :
    (∀ pc u c, Steps (compile (gen triProg)) 0 s pc u c →
      s.regs 2 ≤ u.regs 2 ∧ u.regs 2 ≤ s.regs 2 + words) ↔ 2*s.regs 0 + 1 ≤ words := by
  obtain ⟨safe,pc,m,_,a,_,pre,_,_,peak,_⟩ := tri_peak s
  constructor
  · intro fits
    have h := (fits pc m a pre).2
    omega
  · intro enough p u c run
    obtain ⟨l,h,_⟩ := safe p u c run
    exact ⟨l, by omega⟩

/-- Recompose the split run at the advertised instruction and memory costs. -/
theorem exact_run (s : MSt) (n : Nat) (h : s.regs 0 = n) :
    ∃ t, Steps triImage 0 s triImage.length t
      (mk (16 + 33*n) (2*n + 1) (2*n + 1) (5 + 10*n) 0) ∧
      t.regs 2 = s.regs 2 ∧ t.regs 1 = tri n := by
  subst n
  obtain ⟨_,_,_,t,_,_,pre,post,eq,_,_,sp,res,_⟩ := tri_peak s
  have run := pre.trans post
  rw [eq, total, Nat.add_comm 1] at run
  exact ⟨t,run,sp,res⟩

#print axioms tri_peak
#print axioms fits_iff
#print axioms exact_run
end FormLang.Sys.Call.Audit
