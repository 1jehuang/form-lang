import FormLang.Stage2.SafeLink

namespace FormLang.Stage2.StageSafe
open Isa SelfHost SelfHost.Stage1 SafeLink

/-- Safety does not require disjoint buffers: each iteration preserves both
exclusive ends and advances both cursors while decreasing the word count. -/
theorem copy_safe (s : MSt) (src : s.regs 1 + s.regs 3 ≤ Resource.memoryEnd)
    (dst : s.regs 9 + s.regs 3 ≤ Resource.memoryEnd)
    (srcBase : 0x1200 ≤ s.regs 1) (dstBase : 0x1200 ≤ s.regs 9) : ∃ t, Run copy s t := by
  have fit : Resource.memoryEnd < 2^64 := by decide
  induction n : s.regs 3 generalizing s with
  | zero => exact ⟨s, .w_z n⟩
  | succ k ih =>
    have read : s.regs 1 < Resource.memoryEnd := by omega
    have write : s.regs 9 < Resource.memoryEnd := by omega
    have step : Run copyBody s (lrun copyBody s) :=
      .seq (.basic ⟨srcBase, read⟩) (.seq (.basic ⟨dstBase, write⟩) (.seq (.basic trivial)
        (.seq (.basic (Nat.lt_of_le_of_lt read fit))
          (.seq (.basic (Nat.lt_of_le_of_lt write fit)) (.basic trivial)))))
    obtain ⟨t, rest⟩ := ih (lrun copyBody s)
      (by change s.regs 1 + 1 + (s.regs 3 - 1) ≤ _; omega)
      (by change s.regs 9 + 1 + (s.regs 3 - 1) ≤ _; omega)
      (Nat.le_succ_of_le srcBase) (Nat.le_succ_of_le dstBase)
      (by change s.regs 3 - 1 = k; omega)
    exact ⟨t, .w_nz (by omega) step rest⟩

theorem cBasic_safe (b : Basic) (s : MSt) (_input : At s.mem (s.regs 11) (ser (.basic b)))
    (src : s.regs 11 + (ser (.basic b)).length ≤ Resource.memoryEnd)
    (dst : s.regs 9 + 4 * (compile (.basic b)).length ≤ Resource.memoryEnd)
    (srcBase : 0x1200 ≤ s.regs 11) (dstBase : 0x1200 ≤ s.regs 9) :
    ∃ t, Run cBasic s t := by
  simp only [ser, List.length_cons, encode_basic_length] at src
  have fit : Resource.memoryEnd < 2^64 := by decide
  have inc : s.regs 11 + 1 < 2^64 := by omega
  let prep := li 5 1 ⨾ addI 1 11 5 ⨾ li 3 4
  obtain ⟨t, rest⟩ := copy_safe (lrun prep s) (by change s.regs 11 + 1 + 4 ≤ _; omega) dst
    (Nat.le_succ_of_le srcBase) dstBase
  exact ⟨t, .seq (.seq (.basic trivial) (.seq (.basic inc) (.basic trivial))) rest⟩

theorem cAsm_safe (d : List Instr) (s : MSt) (input : At s.mem (s.regs 11) (ser (.asm d)))
    (src : s.regs 11 + (ser (.asm d)).length ≤ Resource.memoryEnd)
    (dst : s.regs 9 + 4 * (compile (.asm d)).length ≤ Resource.memoryEnd)
    (srcBase : 0x1200 ≤ s.regs 11) (dstBase : 0x1200 ≤ s.regs 9) :
    ∃ t, Run cAsm s t := by
  simp only [ser, List.length_cons, assemble_length] at src
  simp only [compile] at dst
  have fit : Resource.memoryEnd < 2^64 := by decide
  have count : s.mem (s.regs 11 + 1) = d.length := (At_cons.mp (At_cons.mp input).2).1
  have inc : s.regs 11 + 1 < 2^64 := by omega
  have read : s.regs 11 + 1 < Resource.memoryEnd := by omega
  let n := s.mem (s.regs 11 + 1)
  have twice : n + n < 2^64 := by unfold n; omega
  have four : n + n + (n + n) < 2^64 := by unfold n; omega
  have skip : s.regs 11 + 2 < 2^64 := by omega
  let prep := li 5 1 ⨾ addI 17 11 5 ⨾ ldI 3 17 ⨾ addI 3 3 3 ⨾ addI 3 3 3 ⨾ li 5 2 ⨾ addI 1 11 5
  have step : Run prep s (lrun prep s) :=
    .seq (.basic trivial) (.seq (.basic inc)
      (.seq (.basic ⟨Nat.le_succ_of_le srcBase, read⟩) (.seq (.basic twice)
        (.seq (.basic four) (.seq (.basic trivial) (.basic skip))))))
  obtain ⟨t, rest⟩ := copy_safe (lrun prep s)
    (by change s.regs 11 + 2 + (n + n + (n + n)) ≤ _; unfold n; omega)
    (by change s.regs 9 + (n + n + (n + n)) ≤ _; unfold n; omega)
    (Nat.le_trans srcBase (Nat.le_add_right _ 2)) dstBase
  exact ⟨t, .seq step rest⟩

end FormLang.Stage2.StageSafe
