import FormLang.Stage2.NativeLiteralSafeOutput

/-! # Dynamic RV64 safety of the native literal emitter

The quotient bound limits the descent to three pushes. Each saved digit is
biased by one, so the stack registers fit in [0,4096] even when copied.
The output phase has eight cells available, regardless of sign or depth. -/
namespace FormLang.Stage2.NativeLiteral
open Isa SelfHost.Stage1 SafeLink

namespace Runtime
private structure Descend (k : Nat) (s : MSt) : Prop extends Output 8 s where
  mag : s.regs 5 < 2^63
  depth : s.regs 5 < bound k
  test : s.regs 17 = s.regs 5 - (2^31-1)

private theorem save_safe {s : MSt} (h : Output 8 s) (lo : s.regs 6 < 4096)
    (hi : s.regs 13 < 2^63) : OK save s ∧ Output 8 (lrun save s) := by
  rcases h with ⟨rd,a,b,c,room,base⟩
  by_cases z : s.regs 3 = 0
  all_goals
    refine ⟨?_,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;>
      simp [save,digit,copy,large,imm,add,sub,lrun,execB,OK,SafeAt,z,rd,room,base,a,b] <;>
      omega

private theorem push_safe {k : Nat} {s : MSt} (h : Descend (k+1) s) :
    ∃ u, Run (.seq divide save) s u ∧ Descend k u := by
  obtain ⟨t,run,r⟩ := divide_safe s h.mag
  have out : Output 8 t := by
    constructor <;> simp [r.rd,r.a,r.b,r.c,r.ptr,h.rd,h.a,h.b,h.c,h.room,h.base]
  have q := r.hi
  rw [rounded_eq _ h.mag] at q
  have x := h.mag
  have d : s.regs 5 < bound k * 4096 - 2048 := h.depth
  obtain ⟨ok,ho⟩ := save_safe out (by rw [r.lo]; omega) (by omega)
  refine ⟨_,.seq run (.lf (by decide) ok),ho,?_,?_,?_⟩
  all_goals by_cases z : t.regs 3 = 0 <;>
    simp [save,digit,copy,large,imm,add,sub,lrun,execB,z] <;> omega

private theorem body_safe (k : Nat) (s : MSt) (h : Descend k s) : ∃ t, Run body s t := by
  by_cases z : s.regs 17 = 0
  · obtain ⟨t,tail⟩ := output_safe h.toOutput (by have := h.test; omega)
    exact ⟨t,.seq (.w_z z) tail⟩
  cases k with
  | zero =>
    have small : s.regs 5 < 2^31 := h.depth
    have := h.test
    omega
  | succ k =>
    obtain ⟨t,step,ht⟩ := push_safe h
    obtain ⟨u,run⟩ := body_safe k t ht
    cases run with
    | seq first last => exact ⟨u,.seq (.w_nz z step first) last⟩
termination_by k

local infixr:30 " >>> " => Stmt.seq

private theorem stack_safe (s : MSt) (hd : s.regs 4 ≤ 26) (hx : s.regs 5 < 2^63)
    (room : s.regs 2 + 8 ≤ Resource.memoryEnd) (base : 0x1200 ≤ s.regs 2) :
    ∃ t, Run (imm 18 0 >>> imm 19 0 >>> imm 20 0 >>> large >>> body) s t := by
  let u := lrun large (lrun (imm 20 0) (lrun (imm 19 0) (lrun (imm 18 0) s)))
  have init : Descend 3 u := by
    have big : 2^63 ≤ bound 3 := by decide
    refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
      simp [u,large,imm,sub,lrun,execB,hd,room,base,hx] <;> omega
  obtain ⟨t,run⟩ := body_safe 3 u init
  exact ⟨t,.seq (.basic trivial) (.seq (.basic trivial) (.seq (.basic trivial)
    (.seq (.seq (.basic trivial) (.basic trivial)) run)))⟩

private theorem sign_safe (s : MSt) (b m : Nat) (hb : b = 2^63-1) (hm : m = 2^64-1)
    (hn : s.regs 5 < 2^64) :
    ∃ t, Run (imm 8 b >>> sub 3 5 8 >>> Stmt.ifz 3 .skip (imm 8 m >>> sub 5 8 5)) s t ∧
      t.regs 4 = s.regs 4 ∧ t.regs 5 < 2^63 ∧ t.regs 2 = s.regs 2 := by
  let u := lrun (sub 3 5 8) (lrun (imm 8 b) s)
  have cmp : u.regs 3 = s.regs 5 - b := rfl
  by_cases z : u.regs 3 = 0
  · exact ⟨u,.seq (.basic trivial) (.seq (.basic trivial) (.ifz_z z .skip)),rfl,
      by change s.regs 5 < 2^63; omega,rfl⟩
  · exact ⟨_,.seq (.basic trivial) (.seq (.basic trivial)
      (.ifz_nz z (.seq (.basic trivial) (.basic trivial)))),rfl,
      by change m - s.regs 5 < 2^63; omega,rfl⟩

end Runtime

/-- No bounds on initial scratch registers or memory contents are required. -/
theorem emit_safe (s : MSt) (hd : s.regs 4 ≤ 26) (hn : s.regs 5 < 2^64)
    (room : s.regs 2 + 8 ≤ Resource.memoryEnd) (base : 0x1200 ≤ s.regs 2) :
    ∃ t, SafeLink.Run (Sys.gen emit) s t := by
  rw [Runtime.code]
  obtain ⟨u,sign,rd,hx,ptr⟩ := Runtime.sign_safe s _ _ rfl rfl hn
  obtain ⟨t,tail⟩ := Runtime.stack_safe u (rd ▸ hd) hx (ptr ▸ room) (ptr ▸ base)
  cases sign with
  | seq one rest =>
    cases rest with
    | seq two three => exact ⟨t,.seq one (.seq two (.seq three tail))⟩

end FormLang.Stage2.NativeLiteral
