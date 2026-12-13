import FormLang.Stage2.NativeLiteralOutput

/-! The signed-12 and signed-32 base cases, with output and stack frames. -/
namespace FormLang.Stage2.NativeLiteral.Runtime
open Isa SelfHost.Stage1 NativeRuntime
local infixr:30 " >>> " => Stmt.seq

private theorem short_case {d neg x xs s} (ready : Ready d neg x xs s) (hx : x < 2048) :
    Runs (copy 6 5 >>> digit >>> emitChunkStmt (0x13, [(4,7,5), (6,20,0)])) s fun t =>
      Wrote s [0x13 + d*128 + low neg x*1048576] t ∧ Stack d xs t := by
  iterate 2 (apply Runs.seq; apply Runs.lf (by decide))
  let u := lrun digit (lrun (copy 6 5) s)
  have h : Wrote s [] u ∧ Stack d xs u ∧ u.regs 6 = low neg x := by
    rcases ready with ⟨⟨rd,a,b,c,len⟩,sign,input,test⟩
    have rmod : x % 4096 = x := Nat.mod_eq_of_lt (by omega)
    cases neg <;> simp at sign
    all_goals
      refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,?_,len⟩,?_⟩ <;>
        simp [u,digit,copy,imm,sub,add,lrun,execB,sign,input,rd,a,b,c,low,rmod,writeWords]
  rw [← h.2.2]
  apply (short_run h.2.1).mono
  rintro t ⟨w,st⟩
  exact ⟨h.1.trans w,st⟩

private theorem upper_case {d neg x xs s} (ready : Ready d neg x xs s) (hx : x < 2^63) :
    Runs (divide >>> digit >>> Stmt.ifz 3 .skip (imm 8 (2^20) >>> sub 13 8 13) >>> upper) s
      fun t => Wrote s ((0x37 + d*128 + top neg x*4096) :: addLow d 0x1b (low neg x)) t ∧
        Stack d xs t := by
  apply Runs.seq
  apply (divide_run s (by rw [ready.input]; exact hx)).mono
  intro t div
  iterate 2 (apply Runs.seq; apply Runs.lf (by decide))
  let u := lrun (.ifz 3 .skip (imm 8 (2^20) >>> sub 13 8 13)) (lrun digit t)
  have h : Wrote s [] u ∧ Stack d xs u ∧ u.regs 6 = low neg x ∧ u.regs 13 = top neg x := by
    rcases ready with ⟨⟨rd,a,b,c,len⟩,sign,input,test⟩
    rcases div with ⟨⟨m,p,g,r,z,j,k,l⟩,hi,lo⟩
    cases neg <;> simp at sign
    all_goals
      refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,?_,len⟩,?_,?_⟩ <;>
        simp [u,digit,imm,sub,lrun,execB,sign,input,rd,a,b,c,low,top,writeWords,m,p,g,r,j,k,l,hi,lo]
  rw [← h.2.2.1,← h.2.2.2]
  apply (upper_run h.2.1).mono
  rintro v ⟨w,st⟩
  exact ⟨h.1.trans w,st⟩

theorem base_run {d neg x xs s} (ready : Ready d neg x xs s) (hx : x < 2^31) (k : Nat) :
    Runs baseCase s fun t => Wrote s (expand d neg (k+1) x) t ∧ Stack d xs t := by
  unfold baseCase
  iterate 2 (apply Runs.seq; apply Runs.lf (by decide))
  let u := lrun (sub 8 8 5) (lrun (imm 8 2048) s)
  have ru : Ready d neg x xs u :=
    ⟨⟨ready.rd,ready.a,ready.b,ready.c,ready.len⟩,ready.sign,ready.input,ready.test⟩
  have same : Wrote s [] u := ⟨rfl,rfl⟩
  have cmp : u.regs 8 = 2048 - x := by simp [u,imm,sub,lrun,execB,ready.input]
  rw [expand]
  apply Runs.ifz
  · intro h
    change u.regs 8 = 0 at h
    rw [ite_eq_right (show ¬x < 2048 by omega),ite_eq_left hx]
    exact (upper_case ru (by omega)).mono fun t w => ⟨same.trans w.1,w.2⟩
  · intro h
    change u.regs 8 ≠ 0 at h
    have hs : x < 2048 := by omega
    rw [ite_eq_left hs]
    exact (short_case ru hs).mono fun t w => ⟨same.trans w.1,w.2⟩

end FormLang.Stage2.NativeLiteral.Runtime
