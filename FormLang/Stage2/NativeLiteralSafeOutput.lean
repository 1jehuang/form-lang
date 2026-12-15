import FormLang.Stage2.NativeLiteralSafeDivide

/-! Each base case and each pending digit emits at most two words. The
three slots hold biased digits (zero denotes an empty slot). -/
namespace FormLang.Stage2.NativeLiteral.Runtime
open Isa SelfHost.Stage1 NativeRuntime NativeEncoding NativeCompiler SafeLink

structure Output (n : Nat) (s : MSt) : Prop where
  rd : s.regs 4 ≤ 26
  a : s.regs 18 ≤ 4096
  b : s.regs 19 ≤ 4096
  c : s.regs 20 ≤ 4096
  room : s.regs 2 + n ≤ Resource.memoryEnd
  base : 0x1200 ≤ s.regs 2

private theorem chunk {n : Nat} {s : MSt} (h : Output (n+1) s) (c : Chunk)
    (hv : NativeEncoding.Valid c.2) (hw : c.1 + value s c.2 < 2^64) :
    ∃ t, Run (emitChunkStmt c) s t ∧ Output n t ∧ t.regs 6 = s.regs 6 ∧
      t.regs 19 = s.regs 19 ∧ t.regs 20 = s.regs 20 ∧ t.regs 9 = 1 := by
  rcases h with ⟨rd,a,b,d,room,base⟩
  refine ⟨_,emitChunk_safe c s hv hw (by omega) base,?_,?_,?_,?_,?_⟩
  · constructor <;> simp [emitChunk_frame,emitChunk_cursor] <;> omega
  iterate 3 (simp [emitChunk_frame])
  · simp [emitChunkStmt,srun,execB]

private theorem low_safe {n : Nat} {s : MSt} (h : Output (n+1) s) (op : Nat)
    (hop : op < 128) (lo : s.regs 6 < 4096) :
    ∃ t, Run (lowAdd op) s t ∧ Output n t ∧ t.regs 19 = s.regs 19 ∧ t.regs 20 = s.regs 20 := by
  by_cases z : s.regs 6 = 0
  · exact ⟨s,.ifz_z z .skip,⟨h.rd,h.a,h.b,h.c,by have := h.room; omega,h.base⟩,rfl,rfl⟩
  let c : Chunk := (op, [(4,7,5), (4,15,5), (6,20,0)])
  have hw : c.1 + value s c.2 < 2^64 := by have := h.rd; simp [c,value]; omega
  have hv : NativeEncoding.Valid c.2 := by simp [c,NativeEncoding.Valid]
  obtain ⟨t,run,ht,_,b,d,_⟩ := chunk h c hv hw
  exact ⟨t,.ifz_nz z run,ht,b,d⟩

private theorem roll_safe {n : Nat} {u : MSt} (hu : Output n u) :
    ∃ t, Run roll u t ∧ Output n t ∧ t.regs 18 = u.regs 19 ∧ t.regs 19 = u.regs 20 ∧
      t.regs 20 = 0 := by
  have ok : OK roll u := by
    have := hu.b
    have := hu.c
    simp [roll,copy,imm,add,OK,lrun,execB,SafeAt]; omega
  refine ⟨_,.lf (by decide) ok,?_,?_,?_,?_⟩
  · constructor <;> simp [roll,copy,imm,add,lrun,execB,hu.rd,hu.b,hu.c,hu.room,hu.base]
  all_goals simp [roll,copy,imm,add,lrun,execB]

private theorem shift_bound (op : Nat) (hop : op < 2^24) (s : MSt) (rd : s.regs 4 ≤ 26) :
    op + value s [(4,7,5),(4,15,5)] < 2^64 := by
  simp only [value]; omega

private theorem pop_safe {n : Nat} {s : MSt} (h : Output (n+2) s) :
    ∃ t, Run pop s t ∧ Output n t ∧ t.regs 18 = s.regs 19 ∧ t.regs 19 = s.regs 20 ∧
      t.regs 20 = 0 := by
  obtain ⟨t,emit,ht,_,b,c,unit⟩ := chunk h (0xc01013,[(4,7,5),(4,15,5)])
    (by simp [NativeEncoding.Valid]) (shift_bound _ (by decide) s h.rd)
  let v := lrun (sub 6 18 9) t
  have hv : Output (n+1) v := ⟨ht.rd,ht.a,ht.b,ht.c,ht.room,ht.base⟩
  have lo : v.regs 6 < 4096 := by
    change t.regs 18 - t.regs 9 < 4096
    have := ht.a
    omega
  obtain ⟨u,low,hu,bu,cu⟩ := low_safe hv 0x13 (by decide) lo
  obtain ⟨w,run,hw,aw,bw,cw⟩ := roll_safe hu
  have subRun : Run (sub 6 18 9) t v := .basic trivial
  exact ⟨w,.seq emit (.seq subRun (.seq low run)),hw,aw.trans (bu.trans b),bw.trans (cu.trans c),cw⟩

private theorem drain_safe (n : Nat) (s : MSt) (h : Output (2*n) s)
    (a : n < 1 → s.regs 18 = 0) (b : n < 2 → s.regs 19 = 0) (c : n < 3 → s.regs 20 = 0) :
    ∃ t, Run (.whilenz 18 pop) s t := by
  induction n generalizing s with
  | zero => exact ⟨s,.w_z (a (by decide))⟩
  | succ n ih =>
    by_cases z : s.regs 18 = 0
    · exact ⟨s,.w_z z⟩
    rw [Nat.mul_succ] at h
    obtain ⟨t,step,ht,at',bt,ct⟩ := pop_safe h
    obtain ⟨u,tail⟩ := ih t ht (by omega) (by omega) (by omega)
    exact ⟨u,.w_nz z step tail⟩

private theorem upper_safe {s : MSt} (h : Output 8 s) (hi : s.regs 13 ≤ 2^20)
    (lo : s.regs 6 < 4096) : ∃ t, Run upper s t ∧ Output 6 t := by
  obtain ⟨t,emit,ht,d,_⟩ := chunk h (0x37, [(4,7,5), (13,12,0)])
    (by simp [NativeEncoding.Valid]) (by have := h.rd; simp [value]; omega)
  obtain ⟨u,low,hu,_⟩ := low_safe ht 0x1b (by decide) (d ▸ lo)
  exact ⟨u,.seq emit low,hu⟩

private theorem digit_ok (s : MSt) : OK digit s := by
  simp [digit,OK,imm,sub,SafeAt]

private theorem short_safe {s : MSt} (h : Output 8 s) (hx : s.regs 5 < 2048) :
    ∃ t, Run (.seq (copy 6 5) (.seq digit (emitChunkStmt (0x13, [(4,7,5), (6,20,0)])))) s t ∧
      Output 6 t := by
  have cp : OK (copy 6 5) s := by simp [OK,copy,imm,add,lrun,execB,SafeAt]; omega
  let u := lrun digit (lrun (copy 6 5) s)
  have hu : Output 7 u ∧ u.regs 6 < 4096 := by
    rcases h with ⟨rd,a,b,c,room,base⟩
    by_cases z : s.regs 3 = 0 <;> refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
      simp [u,digit,copy,imm,add,sub,lrun,execB,z,rd,a,b,c] <;> omega
  obtain ⟨t,emit,ht,_⟩ := chunk hu.1 (0x13, [(4,7,5), (6,20,0)])
    (by simp [NativeEncoding.Valid]) (by have := hu.1.rd; simp [value]; omega)
  exact ⟨t,.seq (.lf (by decide) cp) (.seq (.lf (by decide) (digit_ok _)) emit),ht⟩

local infixr:30 " >>> " => Stmt.seq

private theorem long_safe {s : MSt} (h : Output 8 s) (hx : s.regs 5 < 2^31) :
    ∃ t, Run (divide >>> digit >>> Stmt.ifz 3 .skip (imm 8 (2^20) >>> sub 13 8 13) >>> upper)
      s t ∧ Output 6 t := by
  have x : s.regs 5 < 2^63 := by omega
  obtain ⟨t,div,r⟩ := divide_safe s x
  let fix := Stmt.ifz 3 .skip (imm 8 (2^20) >>> sub 13 8 13)
  let u := lrun fix (lrun digit t)
  have ok : OK fix (lrun digit t) := by simp [fix,OK,imm,sub,SafeAt]
  have hu : Output 8 u ∧ u.regs 13 ≤ 2^20 ∧ u.regs 6 < 4096 := by
    rcases h with ⟨rd,a,b,c,room,base⟩
    rcases r with ⟨⟨_,ptr,_,d,_,a',b',c'⟩,hi,lo⟩
    rw [rounded_eq _ x] at hi
    by_cases z : t.regs 3 = 0 <;> refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
      simp [u,fix,digit,imm,sub,lrun,execB,z,d,a',b',c',ptr,rd,a,b,c,room] <;> omega
  obtain ⟨v,run,hv⟩ := upper_safe hu.1 hu.2.1 hu.2.2
  exact ⟨v,.seq div (.seq (.lf (by decide) (digit_ok _)) (.seq (.lf (by decide) ok) run)),hv⟩

theorem output_safe {s : MSt} (h : Output 8 s) (hx : s.regs 5 < 2^31) :
    ∃ t, Run (baseCase >>> Stmt.whilenz 18 pop) s t := by
  let u := lrun (sub 8 8 5) (lrun (imm 8 2048) s)
  have hu : Output 8 u := ⟨h.rd,h.a,h.b,h.c,h.room,h.base⟩
  have cmp : u.regs 8 = 2048 - s.regs 5 := rfl
  have base : ∃ t, Run baseCase s t ∧ Output 6 t := by
    by_cases z : u.regs 8 = 0
    · obtain ⟨v,run,hv⟩ := long_safe hu hx
      exact ⟨v,.seq (.basic trivial) (.seq (.basic trivial) (.ifz_z z run)),hv⟩
    · have small : s.regs 5 < 2048 := by omega
      obtain ⟨v,run,hv⟩ := short_safe hu small
      exact ⟨v,.seq (.basic trivial) (.seq (.basic trivial) (.ifz_nz z run)),hv⟩
  obtain ⟨v,run,hv⟩ := base
  obtain ⟨w,tail⟩ := drain_safe 3 v hv (by omega) (by omega) (by omega)
  exact ⟨w,.seq run tail⟩

end FormLang.Stage2.NativeLiteral.Runtime
