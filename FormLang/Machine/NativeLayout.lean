import FormLang.Machine.Admission

namespace FormLang.Machine.NativeLayout
open Proc Primitives

def raw (f : File) : Raw := ⟨RawMemory.check f true⟩

private theorem exclusive {f : File} (a : RawMemory.check f false = true)
    (b : RawMemory.check f true = true) : False := by
  simp only [RawMemory.check, List.all_eq_true, beq_iff_eq] at a b
  have x := congrArg (fun t : File => t[2]?) (a .kZero (by decide))
  have y := congrArg (fun t : File => t[2]?) (b .kFill (by decide))
  change (f.extract 0x15a8 0x15b5)[2]? = some 0xf2 at x
  change (f.extract 0x15a8 0x15b0)[2]? = some 0xd1 at y
  rw [Array.getElem?_extract] at x y
  split at x
  case isFalse => cases x
  split at y
  case isFalse => cases y
  exact (by decide : (0xf2 : UInt8) ≠ 0xd1) (Option.some.inj (x.symm.trans y))

theorem layout {i : Inputs} {f : File} {k : Kernel.Image} (h : Kernel.Admitted i f k) :
    raw f = k.raw := by
  have m := h.memory
  generalize k.raw = r at m ⊢
  obtain ⟨c⟩ := r
  change RawMemory.check f c = true at m
  unfold raw
  cases c with
  | true => rw [m]
  | false =>
    cases e : RawMemory.check f true with
    | false => rfl
    | true => exact (exclusive m e).elim

def helper (r : Raw) (p : Nat) := (ops r).find? (fun o => o.pc r == p)

theorem found {r : Raw} {o : Primitives.Op} (m : o.present r) :
    0x1004bd < o.pc r ∧ o.pc r < r.base ∧ helper r (o.pc r) = some o := by
  suffices ∀ a ∈ ops r, 0x1004bd < a.pc r ∧ a.pc r < r.base ∧
      helper r (a.pc r) = some a from this o m
  obtain ⟨c⟩ := r
  cases c <;> decide

theorem bounds {i : Inputs} {f : File} {k : Kernel.Image} (h : Kernel.Admitted i f k) :
    0x1004bd < k.raw.base ∧ k.raw.base < (text f).limit := by
  obtain ⟨s, mem, _⟩ := List.any_eq_true.mp h.start
  obtain ⟨a,b,c⟩ := range_of_chain h.translated mem
  exact ⟨by unfold Raw.base; split <;> decide, Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le b c)⟩

end FormLang.Machine.NativeLayout
