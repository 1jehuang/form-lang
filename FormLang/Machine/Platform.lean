import FormLang.Machine.FullImage
import FormLang.Machine.Destinations
import FormLang.Machine.VirtualDelivery

/-! Concrete sufficient conditions for the *whole* running proof. The
    environment gives virtual user writes, not an already separated physical
    log. Inside the supervisor we require only ordinary region and saved
    record facts. In particular there is no numerical depth, elapsed time,
    successful decode, or target-execution premise. -/
namespace FormLang.Machine.Platform
open Proc Session EndToEnd SourceClock VirtualDelivery

/-- Ranges concern only explicit, non-slot writes (including REP and FP),
    never compiler stack operations, interrupts or user-mode writes. -/
def Ranges (k : Kernel.Image) (s : State Out) : Prop :=
  ∀ x, s.out.next = .inside x → ∀ p,
    Access.span x s.top (Supervisor.locate k x.pc) = some p → Destinations.Region p

private theorem ceiling (f k w j) : (spec f k w j).top ≤ 0x16d000 := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [spec, advance]
    split
    · exact ih
    · split
      · exact show 0x16cf50 ≤ (0x16d000 : Nat) by decide
      · exact ih
    · exact ih

private theorem high {x : Out} {top : Nat} {r p} (sm : top ≤ 0x16d000)
    (h : Access.span x top r = some p) : p.hi ≤ 0x16d000 := by
  cases r with
  | none => contradiction
  | some r =>
    cases r with
    | site d =>
      simp only [Access.span,Access.site] at h
      split at h <;> cases h
      exact sm
    | port op =>
      simp only [Access.span,Access.port] at h
      split at h <;> cases h <;> first | exact sm | exact Nat.zero_le _
    | _ => contradiction

variable {i : Inputs} {f : File} {k : Kernel.Image}

/-- No external memory-write or stack-depth premise. The two conditions
    use only the source state and the linked call sites. -/
theorem execution (ok : Kernel.admit i f = .ok k) (reset : World) (users : Responses)
    (n : Nat) :
    let w := world reset users
    let s := spec f k (sampled f k w)
    (∀ j < n, Access.Data k (s j)) → (∀ j < n, Ranges k (s j)) →
    FullImage.Through f k w n := by
  intro w s frames ranges
  have elf := (Kernel.admitted ok).elf
  have valid : EndToEnd.Defined f k (sampled f k w) n := by
    apply Ranked.guarded ok (fun j lt => .inr (frames j lt))
    intro j lt
    refine PagedUser.separated elf ?_ (VirtualDelivery.users f k reset users j)
    intro x eq
    cases h : Access.span x (s j).top (Supervisor.locate k x.pc) with
    | none => exact show Access.safe f none = true from rfl
    | some p =>
      exact Destinations.separated elf (high (ceiling f k _ j) h) (ranges j lt x eq p h)
  exact FullImage.through (fun _ l => Clocked.at_cut ok fun _ hj => valid _ (Nat.lt_of_lt_of_le hj l))
    (fun _ t => Running.through ok valid t)

end FormLang.Machine.Platform
