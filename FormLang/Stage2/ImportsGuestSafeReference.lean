import FormLang.Stage2.ImportsGuestSafeIntern
import FormLang.Stage2.ImportsGuestSafeKeyword
import FormLang.Stage2.ImportsGuestSafeLookup

/-! From the saved row cursor to a reference lookup. The name can cost
one node per character and still leave the full unread suffix, a stack
pop and the child's last separator. The same characters pay for a
missing-name batch in its separate arena. -/
namespace FormLang.Stage2.ImportsGuest.Safety

variable {s t u : St} {xs : Tickets} {k e r n : Nat}

private theorem afterName (a : Live xs k e r t) (saved : t.mem (t.regs R.sp+1) = r)
    (b : Room t n) (start : t.regs R.start = t.regs R.p) (stop : t.regs R.stop ≤ r)
    (paid : t.regs R.stop - t.regs R.p + (credit xs k e r + 2) < n)
    (x : Intern false xs t u) (eq : u.regs R.p = t.regs R.stop) (go : Next n) :
    Guard B.lookup u := by
  have top := a.top
  have low := a.stack.bounds.1
  have live : Live xs k e r u := by
    unfold Live; rw [x.limit,x.sp]
    exact a.frame x.db x.mono x.read (fun j lo hi => x.same j lo (by omega))
  have ptr : u.mem (u.regs R.sp+1) = r := by
    rw [x.sp,x.same _ (by omega) (by omega)]; exact saved
  have small := b.cut (show credit xs k e r + 2 ≤ n by omega)
  have room : Room u (credit xs k e r + 2) := by
    unfold Room; rw [x.out,x.requests]
    refine ⟨small.low,small.high,small.base,small.bound,?_⟩
    have := x.growth; have := b.cap; omega
  have first := x.pos; have range := a.text.range; have := a.text.le
  refine lookup live ptr room x.node ?_ ?_ ?_ (by omega) go
  · rw [x.start,start,x.stop]; omega
  · rw [x.stop]; omega
  · rw [x.requests,x.start,start,x.stop]; have := b.bound; omega

private theorem Ref.save (ref : Ref s t e r) (a : Live xs k e (s.regs R.p) s) :
    Live xs k e (s.regs R.p) t ∧ t.mem (t.regs R.sp+1) = r := by
  have := a.top; have := a.stack.bounds.1
  unfold Live; rw [ref.mem,ref.limit,ref.heap,ref.sp]
  exact ⟨a.write (.inl ⟨by omega,by omega⟩) (by omega),ite_eq_left rfl⟩

theorem reference (a : Live xs k e (s.regs R.p) s) (b : Room s (credit xs k e (s.regs R.p)))
    (ref : Ref s t e r) (go : Next (credit xs k e (s.regs R.p))) : Guard B.intern t := by
  obtain ⟨live,ptr⟩ := ref.save a
  have room : Room t (credit xs k e (s.regs R.p)) := by
    unfold Room; rw [ref.heap,ref.out,ref.requests]; exact b
  have lo := ref.paid; have lt := ref.lt; have stop := ref.stop; have hi := ref.hi
  have range := a.text.range
  have paid : t.regs R.stop - t.regs R.p + (credit xs k e r + 2) < credit xs k e (s.regs R.p) := by
    unfold credit due; rw [ite_eq_left (show s.regs R.p < e by omega)]; split <;> omega
  have cap := room.cap
  refine intern live.db ref.start (by omega) lt (by omega) (by omega) ?_ ?_
  · intro u x more nul
    have := x.pos
    exact False.elim (live.text.live _ (by omega) (by omega) nul)
  · intro u x eq _
    exact afterName (live.suffix (by omega) hi) ptr room ref.start stop paid x eq go

end FormLang.Stage2.ImportsGuest.Safety
