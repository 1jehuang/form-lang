import FormLang.Machine.ZoneTick
import FormLang.Machine.RankCheck

/-!
# Running a linked ELF with virtual user responses

The alternatives concern the current source operation. A failed sufficient
condition is not a claim that the hardware will fail, nor do we make an
assumption about later states after the first such operation. The proof
starts at the admitted file in both cases, without any depth hypothesis.
-/
namespace FormLang.Machine.LiveImage
open Proc Supervisor Session EndToEnd SourceClock VirtualDelivery LocalRank

structure Through (f : File) (k : Kernel.Image) (w : World) (n : Nat) : Prop extends
    FullImage.Through f k w n where
  stack : ∀ j ≤ time f k w n, ∃ t, BareCPU.execute f w j = some t ∧ StackZone.Bounded t

/-- Either one of the current recursive calls lacks its source data
    relation, or the given index is exactly the first byte in a protected
    region of an explicit destination. Neither case reports compiler
    prologue, slot, service scratch or implicit user stores. -/
def Witness (f : File) (k : Kernel.Image) (s : State Out) : RankCheck.Obstacle → Prop
  | .rank pc => ∃ x d q vs, s.out.next = .inside x ∧ x.pc = pc ∧ locate k pc = some (.site d) ∧
      d.stmt = .call q vs ∧ ¬DepthData.Values k x.frame.mem x.frame.bp
        (DepthGraph.kind d.owner) (DepthGraph.classify k q)
  | .write pc j => ∃ x p, s.out.next = .inside x ∧ x.pc = pc ∧
      Access.span x s.top (locate k pc) = some p ∧ j < p.count ∧
      Window.area f p.lo p.hi (p.base + UInt64.ofNat j) ∧
      ∀ a < j, ¬Window.area f p.lo p.hi (p.base + UInt64.ofNat a)

variable {i : Inputs} {f : File} {k : Kernel.Image}

/-- No successful execution, installed page tables, call-chain test, or
    bound on elapsed time or outstanding calls is an input. -/
theorem execution (ok : Kernel.admit i f = .ok k) (reset : World) (users : Responses) (n : Nat) :
    let w := world reset users
    let s := spec f k (sampled f k w)
    (∀ j < n, Now k (s j)) → (∀ j < n, PagedUser.Internal f k (s j)) → Through f k w n := by
  intro w s calls stores
  have h := Kernel.admitted ok
  have valid (r) (le : r ≤ n) := RankStep.prefix_ok (n := r) (w := sampled f k w) ok
    (fun j lt => calls j (by omega)) (fun j lt => PagedUser.separated h.elf
      (stores j (by omega)) (VirtualDelivery.users f k reset users j))
  have defined := (valid n (Nat.le_refl _)).2
  exact ⟨FullImage.through (fun r le => Clocked.at_cut ok (valid r le).2)
      (fun j le => Running.through ok defined le),
    fun j le => ZoneTick.bounded ok defined (fun r hr => (valid r hr).1) le⟩

theorem checked (ok : Kernel.admit i f = .ok k) (reset : World) (users : Responses) (n : Nat) :
    let w := world reset users
    let s := spec f k (sampled f k w)
    (∀ j < n, RankCheck.check f k (s j) = none) → Through f k w n := by
  intro w s clean
  exact execution ok reset users n (fun j l => (RankCheck.check_iff.mp (clean j l)).1)
    (fun j l => (RankCheck.check_iff.mp (clean j l)).2)

private theorem least {p : Nat → Prop} (found : ∃ n, p n) : ∃ n, p n ∧ ∀ j < n, ¬p j := by
  classical
  obtain ⟨n,m⟩ := found
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ j < n, p j
    · obtain ⟨j,lt,bad⟩ := smaller; exact ih j lt bad
    · exact ⟨n,m,fun j lt h => smaller ⟨j,lt,h⟩⟩

/-- For every stream of user and device inputs, either every model tick
    is covered or we identify the first failed sufficient condition and
    prove the same guarantees all the way through that boundary. -/
theorem result (ok : Kernel.admit i f = .ok k) (reset : World) (users : Responses) :
    let w := world reset users
    let s := spec f k (sampled f k w)
    ((∀ n, Through f k w n) ∧ ∀ j, RankCheck.check f k (s j) = none) ∨
    ∃ n cause, Through f k w n ∧ (∀ j < n, RankCheck.check f k (s j) = none) ∧
      RankCheck.check f k (s n) = some cause ∧ Witness f k (s n) cause := by
  intro w s
  by_cases all : ∀ j, RankCheck.check f k (s j) = none
  · exact .inl ⟨fun n => checked ok reset users n (fun j _ => all j),all⟩
  obtain ⟨n,bad,before⟩ := least (Classical.not_forall.mp all)
  have clean : ∀ j < n, RankCheck.check f k (s j) = none := fun j lt =>
    Classical.byContradiction (before j lt)
  cases e : RankCheck.check f k (s n) with
  | none => contradiction
  | some a =>
    refine .inr ⟨n,a,checked ok reset users n clean,clean,e,?_⟩
    cases a with
    | rank => exact RankCheck.rank e
    | write => exact RankCheck.write e

/-- One file, one source binding, and arbitrary repeated user entries. -/
theorem end_to_end (ok : Kernel.admit i f = .ok k) :
    FullImage.Verified i f k ∧ ∀ reset users, let w := world reset users
      (∀ j, RankCheck.check f k (spec f k (sampled f k w) j) = none) →
      ∀ n, Through f k w n :=
  ⟨FullImage.verified ok,fun reset users good n => checked ok reset users n (fun j _ => good j)⟩

end FormLang.Machine.LiveImage
