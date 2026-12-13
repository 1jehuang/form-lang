import FormLang.Stage2.NativeLiteralStack

/-! Word-by-word output and digit stack draining, including zero digits. -/
namespace FormLang.Stage2.NativeLiteral.Runtime
open Isa SelfHost.Stage1 NativeRuntime NativeEncoding NativeCompiler
local infixr:30 " >>> " => Stmt.seq

private theorem chunk_run {d xs s} (stack : Stack d xs s) (c : Chunk) (hv : NativeEncoding.Valid c.2) :
    Runs (emitChunkStmt c) s fun t => Wrote s [c.1 + value s c.2] t ∧ Stack d xs t ∧
      t.regs 6 = s.regs 6 ∧ t.regs 9 = 1 := by
  have straight : Straight (emitChunkStmt c) = true := by
    simp [emitChunkStmt,wordStmt,Straight,fields_straight]
  refine ⟨_,_,straight_eval _ straight s,⟨emitChunk_mem c hv s,emitChunk_cursor c s⟩,?_,
    emitChunk_frame c _ (by decide) (by decide) (by decide) (by decide) s,?_⟩
  · rcases stack with ⟨rd,a,b,h,len⟩
    constructor <;> simp [emitChunk_frame,rd,a,b,h,len]
  · simp [emitChunkStmt,srun,execB]

private theorem low_run {d xs s} (stack : Stack d xs s) (op : Nat) :
    Runs (lowAdd op) s fun t => Wrote s (addLow d op (s.regs 6)) t ∧ Stack d xs t := by
  apply Runs.ifz
  · intro h
    rw [addLow,ite_eq_left h]
    exact ⟨s,_,.asm .refl,⟨rfl,rfl⟩,stack⟩
  · intro h
    rw [addLow,ite_eq_right h]
    apply (chunk_run stack (op, [(4,7,5), (4,15,5), (6,20,0)])
      (by simp [NativeEncoding.Valid])).mono
    intro t result
    have e : op + value s [(4,7,5), (4,15,5), (6,20,0)] =
        op + d*128 + d*32768 + s.regs 6*1048576 := by
      have := stack.rd
      simp only [value]; omega
    rw [← e]
    exact ⟨result.1,result.2.1⟩

theorem upper_run {d xs s} (stack : Stack d xs s) :
    Runs upper s fun t => Wrote s ((0x37 + d*128 + s.regs 13*4096) ::
      addLow d 0x1b (s.regs 6)) t ∧ Stack d xs t := by
  apply Runs.seq
  apply (chunk_run stack (0x37, [(4,7,5), (13,12,0)]) (by simp [NativeEncoding.Valid])).mono
  rintro t ⟨one,st,lo,_⟩
  apply (low_run st 0x1b).mono
  rintro u ⟨two,su⟩
  have e : 0x37 + value s [(4,7,5), (13,12,0)] = 0x37 + d*128 + s.regs 13*4096 := by
    have := stack.rd
    simp only [value]; omega
  rw [lo] at two
  rw [← e]
  exact ⟨one.trans two,su⟩

theorem short_run {d xs s} (stack : Stack d xs s) :
    Runs (emitChunkStmt (0x13, [(4,7,5), (6,20,0)])) s fun t =>
      Wrote s [0x13 + d*128 + s.regs 6*1048576] t ∧ Stack d xs t := by
  apply (chunk_run stack (0x13, [(4,7,5), (6,20,0)]) (by simp [NativeEncoding.Valid])).mono
  rintro t ⟨one,st,_⟩
  have e : 0x13 + value s [(4,7,5), (6,20,0)] = 0x13 + d*128 + s.regs 6*1048576 := by
    have := stack.rd
    simp only [value]; omega
  rw [← e]
  exact ⟨one,st⟩

private theorem roll_run {d x xs s} (stack : Stack d (x::xs) s) :
    Wrote s [] (lrun roll s) ∧ Stack d xs (lrun roll s) := by
  have l := stack.len
  rw [List.length_cons] at l
  have h : xs.tail.tail = [] := List.eq_nil_of_length_eq_zero (by simp; omega)
  refine ⟨⟨rfl,rfl⟩,⟨?_,?_,?_,?_,by omega⟩⟩ <;>
    simp [roll,copy,imm,add,lrun,execB,stack.rd,stack.b,stack.c,h,slot]

private theorem pop_run {d x xs s} (stack : Stack d (x::xs) s) :
    Runs pop s fun t => Wrote s ((0xc01013 + d*128 + d*32768) :: addLow d 0x13 x) t ∧
      Stack d xs t := by
  apply Runs.seq
  apply (chunk_run stack (0xc01013, [(4,7,5), (4,15,5)]) (by simp [NativeEncoding.Valid])).mono
  rintro t ⟨one,st,_,unit⟩
  apply Runs.seq
  apply Runs.lf (by decide)
  let v := lrun (sub 6 18 9) t
  have sv : Stack d (x::xs) v := ⟨st.rd,st.a,st.b,st.c,st.len⟩
  have lo : v.regs 6 = x := by simp [v,sub,lrun,execB,st.a,slot,unit]
  apply Runs.seq
  apply (low_run sv 0x13).mono
  rintro u ⟨two,su⟩
  apply Runs.lf (by decide)
  obtain ⟨_,final⟩ := roll_run su
  rw [lo] at two
  have e : 0xc01013 + value s [(4,7,5), (4,15,5)] = 0xc01013 + d*128 + d*32768 := by
    have := stack.rd
    simp only [value]; omega
  rw [← e]
  exact ⟨one.trans (show Wrote t (addLow d 0x13 x) _ from ⟨two.mem,two.ptr⟩),final⟩

def suffix (d : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => ((0xc01013 + d*128 + d*32768) :: addLow d 0x13 x) ++ suffix d xs

theorem drain_run {d xs s} (stack : Stack d xs s) :
    Runs (.whilenz 18 pop) s (Wrote s (suffix d xs)) := by
  induction xs generalizing s with
  | nil => exact ⟨s,_,.w_z stack.a,⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨t,_,a,one,st⟩ := pop_run stack
    obtain ⟨u,_,b,two⟩ := ih st
    exact ⟨u,_,.w_nz (by simp [stack.a,slot]) a b,one.trans two⟩

end FormLang.Stage2.NativeLiteral.Runtime
