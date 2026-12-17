import FormLang.Stage2.ModuleGuestRun

/-!
# Local failure paths for the shipped module splitter

A stop carries the initialized error and length cells to the actual halt.
No predicate about the contents of a tentative job buffer is required.
In particular a path ending at the capacity guard keeps the initial 5,
whereas the four explicit error paths overwrite that cell.
-/
namespace FormLang.Stage2.ModuleGuest

structure Pending (s : St) : Prop where
  status : s.mem 524286 = 5
  size : s.mem 524287 = 0

def Blocked (pc : Cursor) (s : St) : Prop :=
  Pending s → ∃ t, Run pc s B.halt t ∧ 1 ≤ t.mem 524286 ∧ t.mem 524286 ≤ 5 ∧ t.mem 524287 = 0

variable {p q : Cursor} {s t : St}

theorem Pending.move (h : Pending s) (status : t.mem 524286 = s.mem 524286)
    (size : t.mem 524287 = s.mem 524287) : Pending t :=
  ⟨status.trans h.status,size.trans h.size⟩

theorem Blocked.before (h : Blocked q t) (path : Run p s q t)
    (status : t.mem 524286 = s.mem 524286) (size : t.mem 524287 = s.mem 524287) : Blocked p s := by
  intro pending
  obtain ⟨u,run,out⟩ := h (pending.move status size)
  exact ⟨u,path.trans run,out⟩

theorem Blocked.same (h : Blocked q t) (path : Run p s q t) (mem : t.mem = s.mem) : Blocked p s :=
  h.before path (congrFun mem _) (congrFun mem _)

namespace Blocked

theorem invalid : Blocked B.invalid s := fun h =>
  ⟨store s 524286 1,.store (.jump .refl),show 1 ≤ 1 by decide,show 1 ≤ 5 by decide,h.size⟩

theorem bad_import : Blocked B.bad_import s := fun h =>
  ⟨store s 524286 2,.store (.jump .refl),show 1 ≤ 2 by decide,show 2 ≤ 5 by decide,h.size⟩

theorem duplicate : Blocked B.duplicate s := fun h =>
  ⟨store s 524286 3,.store (.jump .refl),show 1 ≤ 3 by decide,show 3 ≤ 5 by decide,h.size⟩

theorem bad_use : Blocked B.bad_use s := fun h =>
  ⟨store s 524286 4,.store (.label (.label .refl)),show 1 ≤ 4 by decide,show 4 ≤ 5 by decide,h.size⟩

theorem bounds : Blocked B.bounds s := by
  intro h
  exact ⟨s,.label .refl,by rw [h.status]; decide,by rw [h.status]; decide,h.size⟩

theorem missing_name : Blocked B.missing_name s := by
  by_cases arg : s.regs R.arg ≠ 0
  · exact (bad_use (s := s)).same (.yes (decide_eq_true arg) .refl) rfl
  exact (invalid (s := s)).same (.no (decide_eq_false arg) (.label .refl)) rfl

end Blocked
end FormLang.Stage2.ModuleGuest
