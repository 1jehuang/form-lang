import FormLang.Machine.EndToEnd

namespace FormLang.Machine.SourceClock
open Proc Supervisor Session EndToEnd

/-- Instruction ticks, not hardware cycles. -/
def width (k : Kernel.Image) (s : State Out) : Nat :=
  match s.out.next with
  | .inside x =>
    match locate k x.pc with
    | some (.site d) => d.cost
    | _ => 1
  | _ => 1

def clock (f : File) (k : Kernel.Image) (w : World) : Nat → Nat × State Out
  | 0 => (0, ColdStart.source f k w.ram w.arg w.cpu w.bank)
  | n+1 =>
    let (j,s) := clock f k w n
    (j + width k s, advance k (w.input j) s)

def time (f : File) (k : Kernel.Image) (w : World) (n : Nat) := (clock f k w n).1

def sampled (f : File) (k : Kernel.Image) (w : World) : World :=
  { w with input := fun n => w.input (time f k w n) }

variable (f : File) (k : Kernel.Image) (w : World)

theorem zero : time f k w 0 = 0 := rfl

private theorem state_eq (n : Nat) : (clock f k w n).2 = spec f k (sampled f k w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spec, ← ih]
    rfl

theorem next (n : Nat) : time f k w (n+1) =
    time f k w n + width k (spec f k (sampled f k w) n) := by
  rw [← state_eq]
  rfl

private theorem step (n : Nat) : time f k w n < time f k w (n+1) := by
  rw [next]
  apply Nat.lt_add_of_pos_right
  unfold width
  split
  · split
    · rename_i d _
      exact positive d.stmt
    · exact Nat.zero_lt_one
  · exact Nat.zero_lt_one

theorem strict {n m : Nat} (lt : n < m) : time f k w n < time f k w m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : n = m
    · subst n; exact step f k w m
    exact Nat.lt_trans (ih (by omega)) (step f k w m)

theorem between (j : Nat) : ∃ n, time f k w n ≤ j ∧ j < time f k w (n+1) := by
  induction j with
  | zero => exact ⟨0, Nat.le_refl _, step f k w 0⟩
  | succ j ih =>
    obtain ⟨n, lo, hi⟩ := ih
    by_cases h : j+1 < time f k w (n+1)
    · exact ⟨n, Nat.le_succ_of_le lo, h⟩
    exact ⟨n+1, by omega, Nat.lt_of_le_of_lt hi (step f k w (n+1))⟩

end FormLang.Machine.SourceClock
