import FormLang.Stage2.NativeLiteralBase

/-! # Total correctness of the Sys RV64 literal emitter

The descent and unwinding are separate loops. The invariant pairs the digits
already saved with enough remaining depth for the next quotient. -/
namespace FormLang.Stage2.NativeLiteral
open Isa SelfHost.Stage1 NativeRuntime

namespace Runtime
private theorem body_run {d neg x xs s} (k : Nat) (ready : Ready d neg x xs s)
    (hx : x < 2^63) (hk : x < bound k) (room : xs.length + k ≤ 3) :
    Runs body s (Wrote s (expand d neg (k+1) x ++ suffix d xs)) := by
  by_cases small : x < 2^31
  · have hz : s.regs 17 = 0 := by rw [ready.test]; omega
    obtain ⟨t,_,base,one,stack⟩ := base_run ready small k
    obtain ⟨u,_,tail,two⟩ := drain_run stack
    exact ⟨u,_,.seq (.w_z hz) (.seq base tail),one.trans two⟩
  cases k with
  | zero => exact False.elim (small hk)
  | succ k =>
    have nz : s.regs 17 ≠ 0 := by rw [ready.test]; omega
    have bounds : next neg x < 2^63 ∧ next neg x < bound k := by
      change x < bound k * 4096 - 2048 at hk
      unfold next
      rw [rounded_eq x hx]
      split <;> omega
    obtain ⟨t,_,push,one,rt⟩ := push_run ready (by omega) hx
    obtain ⟨u,_,run,two⟩ := body_run k rt bounds.1 bounds.2 (by rw [List.length_cons]; omega)
    rw [expand,ite_eq_right (show ¬x < 2048 by omega),ite_eq_right small,List.append_assoc]
    cases run with
    | seq first last => exact ⟨u,_,.seq (.w_nz nz push first) last,one.trans two⟩
termination_by k

private def mag (n : Nat) := if n < 2^63 then n else 2^64-1-n
private def signedPart (s : MSt) (b m : Nat) : MSt :=
  lrun (.ifz 3 .skip (.seq (imm 8 m) (sub 5 8 5)))
    (lrun (sub 3 5 8) (lrun (imm 8 b) s))

private theorem signedPart_eq (s : MSt) (b m : Nat) :
    let t := signedPart s b m
    Wrote s [] t ∧ t.regs 4 = s.regs 4 ∧ t.regs 3 = s.regs 5 - b ∧
      t.regs 5 = (if s.regs 5 - b = 0 then s.regs 5 else m - s.regs 5) := by
  by_cases h : s.regs 5 - b = 0 <;> simp [signedPart,lrun,imm,sub,execB,h] <;> exact ⟨rfl,rfl⟩

private def initStack (t : MSt) (n : Nat) :=
  lrun (.seq (imm 8 n) (sub 17 5 8)) (lrun (imm 20 0) (lrun (imm 19 0) (lrun (imm 18 0) t)))

private theorem initStack_run (t : MSt) (n : Nat) :
    let u := initStack t n
    Wrote t [] u ∧ Stack (5+t.regs 4) [] u ∧
      u.regs 3 = t.regs 3 ∧ u.regs 5 = t.regs 5 ∧ u.regs 17 = t.regs 5 - n := by
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,by decide⟩,rfl,rfl,rfl⟩

private theorem initial (s : MSt) :
    let t := lrun (start .skip) s
    Wrote s [] t ∧ Ready (5+s.regs 4) (decide (2^63 ≤ s.regs 5)) (mag (s.regs 5)) [] t := by
  obtain ⟨a,d,g,x⟩ := signedPart_eq s (2^63-1) (2^64-1)
  obtain ⟨b,r,g1,x1,test⟩ := initStack_run (signedPart s (2^63-1) (2^64-1)) (2^31-1)
  have sign : (s.regs 5 - (2^63-1) ≠ 0) = (2^63 ≤ s.regs 5) := propext (by omega)
  have magnitude : (if s.regs 5 - (2^63-1) = 0 then s.regs 5 else 2^64-1-s.regs 5) =
      mag (s.regs 5) := by unfold mag; split <;> split <;> omega
  rw [d] at r
  rw [g] at g1
  rw [x,magnitude] at x1 test
  have sg : decide ((initStack (signedPart s (2^63-1) (2^64-1)) (2^31-1)).regs 3 ≠ 0) =
      decide (2^63 ≤ s.regs 5) := by simp only [g1,sign]
  exact ⟨a.trans b,⟨r,sg,x1,test⟩⟩

theorem start_run (s : MSt) (hn : s.regs 5 < 2^64) :
    Runs (start body) s (Wrote s (expand (5+s.regs 4) (decide (2^63 ≤ s.regs 5)) 4 (mag (s.regs 5)))) := by
  unfold start
  iterate 7 (apply Runs.seq; apply Runs.lf (by decide))
  obtain ⟨same,ready⟩ := initial s
  have hx : mag (s.regs 5) < 2^63 := by unfold mag; split <;> omega
  have hk : 2^63 ≤ bound 3 := by decide
  apply (body_run 3 ready hx (Nat.lt_of_lt_of_le hx hk) (by decide)).mono
  intro t w
  rw [suffix,List.append_nil] at w
  exact same.trans w
end Runtime

/-- For every supported destination and every 64-bit immediate, the generated
Sys block terminates, writes exactly the backend words and advances r2 by
their actual length. No initial state assumptions on scratch or output memory. -/
theorem emit_run (s : MSt) (hd : s.regs 4 ≤ 26) (hn : s.regs 5 < 2^64) :
    Runs (Sys.gen emit) s fun t =>
      t.mem = writeWords s.mem (s.regs 2) (Backend.Rv64.li (5+s.regs 4) (s.regs 5)) ∧
      t.regs 2 = s.regs 2 + (Backend.Rv64.li (5+s.regs 4) (s.regs 5)).length := by
  rw [Runtime.code,← expand_eq _ _ hd hn]
  exact (Runtime.start_run s hn).mono fun _ w => ⟨w.mem,w.ptr⟩

end FormLang.Stage2.NativeLiteral
