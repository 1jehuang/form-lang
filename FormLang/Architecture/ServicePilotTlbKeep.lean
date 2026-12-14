import FormLang.X86

/-! # TLB entries kept by translations

A translation of `va` only touches TLB keys at `vpn va`, and a usable hit
leaves the TLB unchanged. So supervisor fills on other pages survive any
sequence of user loads and stores. `invlpg` and `movCr3` are separate. -/

namespace FormLang.Architecture.ServicePilotTlbKeep
open FormLang.X86

theorem xmiss_other (s : MSt) (va : Nat) (wr : Bool) {q v : Nat} (ne : v ≠ vpn va) :
    (xmiss s va wr).2.1 q v = s.tlb q v := by
  unfold xmiss
  generalize walkFrom s va = r
  rcases r with ⟨_ | L, n, m⟩
  · rfl
  · dsimp only
    split
    · simp [ne]
    · rfl

theorem xlate_other (s : MSt) (va : Nat) (wr : Bool) {q v : Nat} (ne : v ≠ vpn va) :
    (xlate s va wr).2.1 q v = s.tlb q v := by
  unfold xlate
  split
  · rfl
  · split
    · rfl
    · exact xmiss_other s va wr ne

/-- A usable hit never changes the TLB. -/
theorem xlate_hit (s : MSt) (va : Nat) (wr : Bool) (h : hitOk s va wr = true) :
    (xlate s va wr).2.1 = s.tlb := by
  unfold xlate
  by_cases k : KBASE ≤ va
  · simp [k]
  · simp [k, h]

theorem look_other (s : MSt) (va : Nat) (wr : Bool) {q v : Nat} (ne : v ≠ vpn va) :
    look (xlate s va wr).2.1 q v = look s.tlb q v := by
  simp only [look, xlate_other s va wr ne]

end FormLang.Architecture.ServicePilotTlbKeep
