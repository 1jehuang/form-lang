import FormLang.Stage2.ModuleGuestSafeInput
import FormLang.Stage2.ModuleGuestSafeRow
import FormLang.Stage2.ModuleGuestSafeHeader
import FormLang.Stage2.ModuleGuestGuardFinish

/-! Declarations are processed in two passes sharing an allocation budget.
The imported section can spend its closing NUL. The saved local cursor is
strictly beyond that NUL, so resuming there needs no fresh allocation. -/
namespace FormLang.Stage2.ModuleGuest.Safety

variable {d : Region} {s : St} {m u : Mem} {p q h n t o bound md : Nat}

theorem Region.saved (d : Region) (i : Nat) (lo : d.base ≤ i) (hi : i ≤ d.last) : Saved i := by
  have := d.floor
  have := d.away
  unfold Saved
  omega

theorem Text.preserve (txt : Text d m) (same : ∀ i, d.base ≤ i → i ≤ d.last → u i = m i) :
    Text d u := by
  have := d.first
  have := d.second
  exact ⟨(same _ (by omega) (by omega)).trans txt.imports,
    (same _ (by omega) (Nat.le_refl _)).trans txt.localEnd,
    fun i lo hi => by rw [same _ lo (Nat.le_of_lt hi)]; exact txt.ascii i lo hi⟩

structure Pass (d : Region) (p : Nat) (m : Mem) (h n t o : Nat) : Prop where
  text : Text d m
  resume : d.root ≤ m 5002 ∧ m 5002 ≤ d.last
  forest : Forest h m
  paid : Credit d.base p h n t (m 524285)
  out : 1048576 ≤ o ∧ o ≤ 2097152

abbrev Charged (d : Region) (p : Nat) (s : St) := Pass d p s.mem (s.regs R.heap)
  (s.regs R.names) (s.regs R.terms) (s.regs R.out)

theorem Pass.mono (a : Pass d p m h n t o) (le : p ≤ q) : Pass d q m h n t o :=
  { a with paid := a.paid.mono le }

private def Exit (d : Region) (bound md : Nat) := ∀ {s : St}, Charged d (bound+1) s →
  s.regs R.mode = md → Guard B.section_done s

private def Later (d : Region) (bound md p : Nat) := ∀ {s : St}, Charged d (s.regs R.line) s →
  s.regs R.mode = md → p < s.regs R.line → s.regs R.line ≤ bound → Guard B.row s

private theorem declaration (a : Charged d (s.regs R.line) s) (mode : s.regs R.mode = md)
    (active : md ≠ 0) (start : d.base ≤ s.regs R.line) (lo : s.regs R.line ≤ s.regs R.stop)
    (hi : s.regs R.stop ≤ bound) (cur : s.regs R.line ≤ s.regs R.p) (last : bound ≤ d.last)
    (nul : ∀ {m}, Text d m → m bound = 0) (exit : Exit d bound md)
    (more : Later d bound md (s.regs R.line)) : Guard B.declaration s := by
  have cap := Nat.le_trans last d.cap
  have endAt := Nat.le_trans hi last
  let r : Row := ⟨d.base,s.regs R.line,s.regs R.stop,md,s.mem,start,lo,
    Nat.le_trans endAt d.width,Nat.le_trans hi cap,fun i left right =>
      ⟨d.saved i (by omega) (by omega),a.text.ascii i (by omega) (by omega)⟩⟩
  have frame : OK r r.line s := Frame.start (fun _ _ => rfl) a.forest a.paid a.out rfl rfl mode
  refine .yes ⟨trivial,trivial⟩ (decide_eq_true (show s.regs R.mode ≠ 0 by omega))
    (header frame cur a.paid ?_)
  intro v f
  have stop : v.regs R.stop = s.regs R.stop := f.stop
  have pass : Charged d (v.regs R.stop+1) v := by
    rw [stop]
    refine ⟨a.text.preserve (fun i l h => f.saved _ (d.saved i l h)),?_,f.forest,
      f.credit (Nat.le_succ _),f.out⟩
    rw [f.saved _ (.inl rfl)]
    exact a.resume
  have high : v.regs R.stop ≤ bound := by omega
  refine line_done high cap (nul pass.text) (exit (pass.mono (Nat.succ_le_succ high)) f.mode) ?_
  intro lt
  exact more pass f.mode (show s.regs R.line < v.regs R.stop+1 by omega) lt

private theorem rows (a : Charged d (s.regs R.line) s) (mode : s.regs R.mode = md)
    (active : md ≠ 0) (start : d.base ≤ s.regs R.line) (hi : s.regs R.line ≤ bound)
    (last : bound ≤ d.last) (nul : ∀ {m}, Text d m → m bound = 0) (exit : Exit d bound md) :
    Guard B.row s := by
  induction fuel : bound - s.regs R.line using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine row hi (Nat.le_trans last d.cap) (nul a.text)
      (fun i l h => a.text.ascii i (by omega) (by omega))
      (exit (a.mono (Nat.le_succ_of_le hi)) mode) ?_
    intro v keep lo endAt cur
    have phase := keep.mode.trans mode
    have left : d.base ≤ v.regs R.line := by rwa [keep.line]
    have pass : Charged d (v.regs R.line) v := by
      unfold Charged
      rw [keep.line,keep.mem,keep.heap,keep.names,keep.terms,keep.out]
      exact a
    refine ⟨declaration pass phase active left lo endAt cur last nul exit ?_,
      fun zero => False.elim (active (phase.symm.trans zero))⟩
    intro u next phase' adv high
    rw [keep.line] at adv
    exact ih (bound - u.regs R.line) (by omega) next phase' (by omega) high rfl

private theorem localExit : Exit d d.last 2 := by
  intro s a mode
  have := d.width
  have := a.paid.names
  have := a.paid.terms
  have ne : s.regs R.mode ≠ 1 := by omega
  exact .no ⟨trivial,trivial⟩ (decide_eq_false ne) (.yes ⟨trivial,trivial⟩ (decide_eq_true mode)
    (finish a.out ⟨a.paid.names.1,by omega⟩ ⟨a.paid.terms.1,by omega⟩))

private theorem importExit : Exit d (d.root-1) 1 := by
  intro s a mode
  have := d.first
  have := a.resume
  have start : d.base ≤ s.mem 5002 := by omega
  have le : d.root-1+1 ≤ s.mem 5002 := by omega
  exact .yes ⟨trivial,trivial⟩ (decide_eq_true mode)
    (.assign (by mod_bounds) (.assign trivial (.jump (rows (md := 2) (a.mono le) rfl (by decide)
      start a.resume.2 (Nat.le_refl _) (fun txt => txt.localEnd) localExit))))

theorem sections (a : Charged d d.base s) (first : s.regs R.line = d.base)
    (mode : s.regs R.mode = 1) : Guard B.row s := by
  have := d.first
  have := d.second
  exact rows (a.mono (Nat.le_of_eq first.symm)) mode (by decide) (Nat.le_of_eq first.symm)
    (show s.regs R.line ≤ d.root-1 by omega) (by omega) (fun txt => txt.imports) importExit

end FormLang.Stage2.ModuleGuest.Safety
