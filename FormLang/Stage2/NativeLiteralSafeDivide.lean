import FormLang.Stage2.NativeLiteralRun
import FormLang.Stage2.NativeBasicSafe

/-! The division scan keeps its remainder below bit 63 and grows the
quotient by at most one bit per iteration. -/
namespace FormLang.Stage2.NativeLiteral.Runtime
open Isa SelfHost.Stage1 SafeLink NativeEncoding

private structure ScanBound (k : Nat) (s : MSt) : Prop where
  one : s.regs 9 = 1
  bit : s.regs 16 = 2^62
  q : s.regs 13 < 2^k
  r : s.regs 14 < 2^63

private theorem scan_step {s : MSt} {k : Nat} (h : ScanBound k s) (hk : k < 51) :
    OK scanStep s ∧ ScanBound (k+1) (lrun scanStep s) ∧
      (lrun scanStep s).regs 15 = s.regs 15 - 1 := by
  have b := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ 51 by omega)
  rcases h with ⟨one, bit, q, r⟩
  by_cases e : 2^62 - s.regs 14 = 0
  all_goals
    refine ⟨?_, ⟨?_,?_,?_,?_⟩, ?_⟩ <;>
      simp [OK,Backend.Rv64.Safe,scanStep,add,sub,lrun,execB,bit,one,e,Nat.pow_succ _ k] <;>
      omega

private theorem scan_safe (n k : Nat) (s : MSt) (h : ScanBound k s)
    (count : s.regs 15 = n) (len : k+n = 51) :
    ∃ t, Run (.whilenz 15 scanStep) s t ∧ ScanBound 51 t := by
  induction n generalizing k s with
  | zero =>
    have : k = 51 := by omega
    exact ⟨s, .w_z count, this ▸ h⟩
  | succ n ih =>
    obtain ⟨ok,step,dec⟩ := scan_step h (by omega)
    obtain ⟨t,run,ht⟩ := ih _ _ step (by omega) (by omega)
    exact ⟨t,.w_nz (by omega) (.lf (by decide) ok) run,ht⟩

/-- Recover an existing functional invariant on the safe run by determinism. -/
theorem post_of_run {a s t Q} (run : Run a s t) (spec : Runs a s Q) : Q t := by
  obtain ⟨_,e⟩ := run.eval
  obtain ⟨u,_,e',p⟩ := spec
  exact (Eval.det e' e).1 ▸ p

private theorem finish_safe {s : MSt} (h : ScanBound 51 s) : ∃ t, Run finish s t := by
  have q := h.q
  have cp : OK (copy 8 13) s := by simp [OK,copy,imm,add,lrun,execB,Backend.Rv64.Safe]; omega
  let t := lrun (copy 8 13) s
  have dbl := NativeRuntime.double_safe 12 t (by simp [t,copy,lrun,imm,add,execB]; omega)
  let u := srun (doubleStmt 12) t
  have inc : u.regs 13 + u.regs 9 < 2^64 := by
    simp [u,double_run,t,copy,lrun,imm,add,execB,h.one]
    omega
  refine ⟨_, .seq (.lf (by decide) cp) (.seq dbl (.lf (by decide) ?_))⟩
  change OK _ u
  simp [OK,sub,imm,add,lrun,execB,Backend.Rv64.Safe]
  exact fun _ => inc

theorem divide_safe (s : MSt) (hx : s.regs 5 < 2^63) :
    ∃ t, Run divide s t ∧ Result s t := by
  have cp : OK (copy 14 5) (lrun (imm 13 0) s) := by
    simp [OK,copy,imm,add,lrun,execB,Backend.Rv64.Safe]; omega
  let init := lrun (imm 9 1) (lrun (imm 16 (2^62)) (lrun (imm 15 51)
    (lrun (copy 14 5) (lrun (imm 13 0) s))))
  have h : ScanBound 0 init := by
    constructor <;> simp [init,imm,copy,add,lrun,execB,hx]
  obtain ⟨t,scan,ht⟩ := scan_safe 51 0 init h rfl rfl
  obtain ⟨u,tail⟩ := finish_safe ht
  have run : Run divide s u :=
    .seq (.basic trivial) (.seq (.lf (by decide) cp) (.seq (.basic trivial)
      (.seq (.basic trivial) (.seq (.basic trivial) (.seq scan tail)))))
  exact ⟨u,run,post_of_run run (divide_run s hx)⟩

end FormLang.Stage2.NativeLiteral.Runtime
