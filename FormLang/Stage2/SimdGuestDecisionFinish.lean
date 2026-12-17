import FormLang.Stage2.SimdGuestDecisionFrame
import FormLang.Stage2.SimdGuestDecisionBranch
import FormLang.Stage2.SimdGuestDecisionPayload

/-! Even after the terminal relocation check, the plan and payload must
both be exhausted. A valid branch map and u32 copy are separate checks.
The latter happens on the patched, not the original, input RAM. -/
namespace FormLang.Stage2.SimdGuest.Decision

def relocate (l : Layout) (u : Walk) : Verdict :=
  match branchCheck u.mem u.pc u.row with
  | none => .refused .branch
  | some m => payloadCheck m l.body l.stop u.row

def finishCheck (l : Layout) (u : Walk) : Verdict :=
  if u.plan ≠ l.image then .refused .unusedPlan else
  if u.row ≤ 1 then .refused .noBody else
  if u.rv ≠ l.stop then .refused .unusedPayload else relocate l u

variable {l : Layout} {u : Walk} {s : St}

private theorem relocate_path (h : Live l u) (f : Matches l u s) (lo : 1 < u.row)
    (i : s.regs R.i = 0) (j : s.regs R.j = 9000000) :
    Completes B.branch s (relocate l u) := by
  have out : s.regs R.out = 9000000 + 4 * s.regs R.row := by rw [f.out, f.row]; rfl
  have path := branch_path s i j out
  rw [f.mem, f.pc, f.row, f.body, f.stop, f.out] at path
  unfold relocate
  cases result : branchCheck u.mem u.pc u.row with
  | none =>
    rw [result] at path
    obtain ⟨t, run, frame⟩ := path
    exact ⟨_, run, h.status.frame (fun a ha => frame a (by omega))⟩
  | some m =>
    rw [result] at path
    obtain ⟨t, run, mem, body, stop, last, frame⟩ := path
    have clear : Clear t.mem := by
      rw [mem]; exact h.status.frame (fun a ha => frame a (by omega))
    have hi : 4 * u.row ≤ 65536 := by have := h.count; have := h.compact; omega
    rw [← mem]
    exact Completes.pre run (payload_path t l u.row h.bounds lo hi body stop last clear)

theorem finish_path (h : Live l u) (f : Matches l u s) :
    Completes B.finish s (finishCheck l u) := by
  have clear : Clear s.mem := by rw [f.mem]; exact h.status
  unfold finishCheck
  split
  · rename_i bad
    have ne : s.regs R.plan ≠ s.regs R.image := by rw [f.plan, f.image]; exact bad
    exact ⟨_, .yes (l := .halt) (decide_eq_true ne) .refl, clear⟩
  rename_i plans
  have same : ¬s.regs R.plan ≠ s.regs R.image := by rw [f.plan, f.image]; exact plans
  refine Completes.pre (Run.no (decide_eq_false same) .refl) ?_
  split
  · rename_i bad
    have few : s.regs R.row ≤ 1 := by rw [f.row]; exact bad
    exact ⟨_, .yes (l := .halt) (decide_eq_true few) .refl, clear⟩
  rename_i rows
  have many : ¬s.regs R.row ≤ 1 := by rw [f.row]; exact rows
  refine Completes.pre (Run.no (decide_eq_false many) .refl) ?_
  split
  · rename_i bad
    have ne : s.regs R.rv ≠ s.regs R.end := by rw [f.rv, f.stop]; exact bad
    exact ⟨_, .yes (l := .halt) (decide_eq_true ne) .refl, clear⟩
  rename_i filled
  have exactEnd : ¬s.regs R.rv ≠ s.regs R.end := by rw [f.rv, f.stop]; exact filled
  let t := setReg (setReg s R.i 0) R.j 9000000
  have next : Matches l u t :=
    ⟨⟨f.image, f.body, f.stop, f.table, f.groups⟩, f.mem, f.plan, f.src, f.rv, f.row, f.pc, f.out⟩
  exact Completes.pre (.no (decide_eq_false exactEnd) (.assign (.assign (.label .refl))))
    (relocate_path h next (Nat.lt_of_not_le rows) rfl rfl)

end FormLang.Stage2.SimdGuest.Decision
