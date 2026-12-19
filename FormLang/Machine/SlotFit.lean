import FormLang.Machine.Sites

namespace FormLang.Machine.SlotFit

def operand (k : Nat) : Proc.Val → Bool
  | .slot i => decide (i < k)
  | .lit _ => true

def bounded (k : Nat) (s : Proc.Stmt) : Bool :=
  decide (k ≤ 4000) && match s with
  | .enter n slots => decide (slots = k ∧ n ≤ k ∧ n ≤ 6)
  | .assign i x | .load i _ x _ => decide (i < k) && operand k x
  | .binary i _ x y => decide (i < k) && operand k x && operand k y
  | .addr i _ | .capture i => decide (i < k)
  | .store _ x y _ | .branch _ x y _ => operand k x && operand k y
  | .jump _ => true
  | .call _ xs => decide (xs.length ≤ 6) && xs.all (operand k)
  | .leave x => operand k x

private def counts (ss : List Proc.Site) : Std.HashMap String Nat :=
  ss.foldl (fun m t => match t.stmt with
    | .enter _ k => m.insert t.owner k
    | _ => m) {}

/-- Missing entries get a sentinel rejected by the frame cap. -/
def accept (ss : List Proc.Site) : Bool :=
  let m := counts ss
  ss.all fun t => bounded (m.getD t.owner 4001) t.stmt

theorem valid {ss} (h : accept ss = true) :
    ∃ size : String → Nat, ∀ t ∈ ss, bounded (size t.owner) t.stmt = true := by
  exact ⟨fun owner => (counts ss).getD owner 4001, List.all_eq_true.mp h⟩

theorem limit {k s} (h : bounded k s = true) : k ≤ 4000 := by
  unfold bounded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem enter {k n slots} (h : bounded k (.enter n slots) = true) :
    slots = k ∧ n ≤ k ∧ n ≤ 6 := by
  simpa [bounded, limit h] using h

example : bounded 1 (.store .q (.lit 0) (.slot 1) 0) = false := by decide
example : bounded 7 (.enter 7 7) = false := by decide

theorem frameSize_exact {k : Nat} (h : k ≤ 4000) :
    (Proc.frameSize k).toNat = ((k + 1) / 2) * 16 := by
  rw [Proc.frameSize, UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
  change _ < 18446744073709551616
  omega

theorem frameSize_bounds {k : Nat} (h : k ≤ 4000) :
    8 * k ≤ (Proc.frameSize k).toNat ∧ (Proc.frameSize k).toNat ≤ 32000 := by
  rw [frameSize_exact h]
  omega

theorem slot_extent {k i : Nat} (h : k ≤ 4000) (hi : i < k) :
    (8 * UInt64.ofNat (i + 1)).toNat = 8 * (i + 1) ∧
    8 * (i + 1) ≤ (Proc.frameSize k).toNat := by
  constructor
  · rw [UInt64.toNat_mul, UInt64.toNat_ofNat]
    change (8 * ((i + 1) % 18446744073709551616)) % 18446744073709551616 = _
    omega
  · have := frameSize_bounds h
    omega

end FormLang.Machine.SlotFit
