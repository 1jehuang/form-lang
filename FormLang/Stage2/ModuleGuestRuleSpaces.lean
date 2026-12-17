import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestContract

/-! In `statement_space` the increment follows a space. In `rule_space`
it precedes the test. Starting the second loop just after the increment
gives both loops the same invariant over the unconsumed bytes. -/
namespace FormLang.Stage2.ModuleGuest.Rules
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t u : St} {xs : Cells}

/-- The search loop may call the shared keyword recognizer and record a
candidate split, but it cannot change the goal start or any memory. -/
structure Frame (s t : St) : Prop where
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → i ≠ R.key → i ≠ R.start → i ≠ R.split →
    t.regs i = s.regs i

theorem Frame.trans (a : Frame s t) (b : Frame t u) : Frame s u :=
  ⟨b.mem.trans a.mem,fun i h j k l m => (b.regs i h j k l m).trans (a.regs i h j k l m)⟩

theorem Frame.line (f : Frame s t) : t.regs R.line = s.regs R.line :=
  f.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Frame.stop (f : Frame s t) : t.regs R.stop = s.regs R.stop :=
  f.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Frame.target (f : Frame s t) : t.regs R.target = s.regs R.target :=
  f.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)

def spaceTest (rule : Bool) := if rule then B.rule_space.tail else B.statement_space
def spaceDone (rule : Bool) := if rule then B.keyword else B.statement

structure Spaced (rule : Bool) (xs : Cells) (s t : St) : Prop where
  run : Run (spaceTest rule) s (spaceDone rule) t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → t.regs i = s.regs i
  pos : s.regs R.p ≤ t.regs R.p
  data : At t.mem (t.regs R.p) (strip xs)
  stop : t.regs R.p + (strip xs).length = t.regs R.stop

theorem spaces (rule : Bool) (ne : strip xs ≠ []) (data : At s.mem (s.regs R.p) xs)
    (stop : s.regs R.p + xs.length = s.regs R.stop) : ∃ t, Spaced rule xs s t := by
  induction xs generalizing s with
  | nil => exact False.elim (ne rfl)
  | cons c xs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    rw [List.length_cons] at stop
    have live : ¬ s.regs R.p ≥ s.regs R.stop := by omega
    by_cases small : c ≤ 32
    · have eq : strip (c :: xs) = strip xs := by simp [strip,space,small]
      let u := setReg s R.p (s.regs R.p + 1)
      have step : Run (spaceTest rule) s (spaceTest rule) u := by
        cases rule
        · exact .no (decide_eq_false live) (.no (decide_eq_false
            (show ¬ s.mem (s.regs R.p) > 32 by omega)) (.assign (.jump .refl)))
        · exact .no (decide_eq_false live) (.yes (decide_eq_true
            (show s.mem (s.regs R.p) ≤ 32 by omega)) (.assign .refl))
      obtain ⟨t,out⟩ := ih (s := u) (by rwa [eq] at ne) tl
        (by change s.regs R.p + 1 + xs.length = s.regs R.stop; omega)
      refine ⟨t,step.trans out.run,out.mem,fun i h => (out.regs i h).trans (ite_eq_right h),
        Nat.le_trans (Nat.le_succ _) out.pos,?_,?_⟩
      · rw [eq]; exact out.data
      · rw [eq]; exact out.stop
    · have eq : strip (c :: xs) = c :: xs := by simp [strip,space,small]
      refine ⟨s,?_,rfl,fun _ _ => rfl,Nat.le_refl _,by rwa [eq],by rwa [eq,List.length_cons]⟩
      cases rule
      · exact .no (decide_eq_false live) (.yes (decide_eq_true
          (show s.mem (s.regs R.p) > 32 by omega)) .refl)
      · exact .no (decide_eq_false live) (.no (decide_eq_false
          (show ¬ s.mem (s.regs R.p) ≤ 32 by omega)) (.jump .refl))

theorem strip_ok (ok : ∀ c ∈ xs, c ≤ 127) : ∀ c ∈ strip xs, c ≤ 127 := by
  intro c hc
  have mem : c ∈ xs.takeWhile space ++ strip xs := List.mem_append_right _ hc
  exact ok c (by simpa [strip] using mem)

end FormLang.Stage2.ModuleGuest.Rules
