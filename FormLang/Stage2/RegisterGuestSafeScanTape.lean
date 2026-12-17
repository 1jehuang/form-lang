import FormLang.Stage2.RegisterGuestSafeScanFrame
import FormLang.Stage2.RegisterGuestSafeScanNumber

/-! The writes to the token prefix, including the optional closing LF.
The last and the first words of each triple have distinct roles: only
the first is ever a name. The other fields can be arbitrary words. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Lexing

abbrev Live (stop pending : Nat) (s : St) :=
  Bounds stop (s.regs R.p) (s.regs R.heap) (s.regs R.cursor) pending s.mem

/-- Safe to restart the outer scanner at or beyond the next position. -/
def Restart (stop p : Nat) :=
  ∀ {t : St}, p ≤ t.regs R.p → Live stop 0 t → Guard B.scan t

variable {s : St} {stop p q : Nat}

theorem Restart.later (tail : Restart stop p) (le : p ≤ q) : Restart stop q :=
  fun above => tail (Nat.le_trans le above)

private theorem tagged {h k v : Nat} {m : Nat → Nat} (ok : Tag h v) :
    Tag h (Isa.upd m k v k) := by
  rw [Isa.upd,ite_eq_left rfl]
  exact ok

private theorem token (b : Live stop 3 s) (ok : Tag (s.regs R.heap) (s.mem (s.regs R.cursor)))
    (tail : Restart stop (s.regs R.p)) : Guard B.token s := by
  have := b.max.2.2
  refine .store (by reg_bounds) (.assign (by reg_bounds) (.assign trivial (.jump ?_)))
  refine tail (Nat.le_refl _) ((b.put (Nat.le_add_right _ 1) (by omega)).commit ?_)
  change Tag _ (Isa.upd s.mem (s.regs R.cursor+1) (s.regs R.gap) (s.regs R.cursor))
  rw [Isa.upd,ite_eq_right (by omega)]
  exact ok

theorem name_token (b : Live stop 3 s) (node : Node (s.regs R.heap) (s.regs R.name))
    (tail : Restart stop (s.regs R.p)) : Guard B.name_token s := by
  have := b.max.2.2
  have nz : s.regs R.name ≠ 0 := by have := node.1; omega
  have tag := b.put (v := s.regs R.name) (Nat.le_refl _) (by omega)
  exact .store (by reg_bounds) (.jump (token tag (tagged ⟨nz,fun _ => node⟩) tail))

private theorem literal (b : Live stop 3 s) (tail : Restart stop (s.regs R.p)) :
    Guard B.literal s := by
  have := b.max.2.2
  refine .store (by reg_bounds) (.store (by reg_bounds) (.label ?_))
  have tag := b.put (v := 1) (Nat.le_refl _) (by omega)
  have value := tag.put (v := s.regs R.val) (Nat.le_add_right _ 2) (by omega)
  refine token value ?_ tail
  change Tag _ (Isa.upd (Isa.upd s.mem (s.regs R.cursor) 1) (s.regs R.cursor+2)
    (s.regs R.val) (s.regs R.cursor))
  rw [Isa.upd,ite_eq_right (by omega)]
  exact tagged ⟨by decide, fun impossible => by omega⟩

theorem number (b : Live stop 0 s) (lo : 524288 ≤ s.regs R.p) (hi : s.regs R.p < stop)
    (ch : s.regs R.ch ≤ 57) (tail : Restart stop (s.regs R.p+1)) : Guard B.numeral s := by
  apply numeral b.input.hi b.input.zero hi ch
  intro t mem heap cursor step pos _
  refine literal ?_ (tail.later step)
  unfold Live
  rw [mem,heap,cursor]
  exact b.source lo step pos

theorem symbol (b : Live stop 0 s) (lo : 524288 ≤ s.regs R.p) (hi : s.regs R.p < stop)
    (pos : 0 < s.regs R.ch) (ch : s.regs R.ch ≤ 127)
    (tail : Restart stop (s.regs R.p+1)) : Guard B.symbol s := by
  have := b.max.2.2
  have := b.max.1
  refine .store (by reg_bounds) (.assign (by reg_bounds) (.jump ?_))
  have next := b.source lo (Nat.lt_succ_self _) hi
  have tag := next.put (v := s.regs R.ch) (Nat.le_refl _) (by omega)
  have good : Tag (s.regs R.heap) (s.regs R.ch) := ⟨by omega,fun _ => by omega⟩
  exact token tag (tagged good) tail

private theorem terminated (decl : DeclCut)
    (a : Data stop (s.regs R.heap) (s.regs R.cursor) s.mem)
    (heap : s.regs R.heap ≤ 3000000) (lo : 1500012 ≤ s.regs R.cursor)
    (hi : s.regs R.cursor < 2000000) : Guard B.terminated s := by
  refine .store (by reg_bounds) (.assign trivial ?_)
  have final := a.put (v := 0) (Nat.le_refl _) hi
  refine decl (heap := s.regs R.heap) (stop := s.regs R.cursor)
    ⟨⟨heap,lo,hi,a.stride,?_,?_,?_,final.forest.labels⟩,rfl,?_,?_⟩
  · exact ite_eq_left (Eq.refl _)
  · exact (final.tags 1500006 (by decide) (by omega) (by decide)).1
  · intro i left right align
    exact (final.tags i (by omega) right align).2
  · exact (final.tags 1500000 (by decide) (by omega) (by decide)).1
  · exact (final.tags 1500009 (by decide) (by omega) (by decide)).1

private theorem parse (decl : DeclCut) (b : Live stop 0 s) (source : 524288 ≤ s.regs R.p) :
    Guard B.parse s := by
  have lo : 1500012 ≤ s.regs R.cursor := b.earned.2.2.2 (by omega)
  have heap := b.max.2.1
  have hi := b.max.2.2
  refine .branch ⟨trivial,trivial⟩ (fun _ => terminated decl b.toData heap lo (by omega)) ?_
  intro _
  refine .store (by reg_bounds) (.store (by reg_bounds) (.assign (by reg_bounds) (.label ?_)))
  have tag := b.toData.put (v := 10) (Nat.le_refl _) (by omega)
  have gap := tag.put (v := 0) (Nat.le_add_right _ 1) (by omega)
  refine terminated decl (gap.commit ?_) heap (Nat.le_trans lo (Nat.le_add_right _ _)) hi
  rw [Isa.upd,ite_eq_right (by omega)]
  exact tagged ⟨by decide, fun impossible => by omega⟩

theorem end_text (decl : DeclCut) (b : Live stop 0 s) (done : 5025 ≤ s.regs R.p)
    (tail : Restart stop (s.regs R.p+1)) : Guard B.end_text s := by
  have pos := b.place
  unfold Place at pos
  refine .branch ⟨trivial,trivial⟩ ?_ ?_
  · intro hit
    have ne : s.regs R.p ≠ 5025 := of_decide_eq_true hit
    exact parse decl b (by omega)
  · intro miss
    have neq : ¬s.regs R.p ≠ 5025 := of_decide_eq_false miss
    have eq : s.regs R.p = 5025 := by omega
    refine .assign trivial (.jump ?_)
    have step : s.regs R.p+1 ≤ 524288 := by omega
    unfold Live at b
    rw [eq] at b
    exact tail step b.redirect

end FormLang.Stage2.RegisterGuest.Safety.Lexing
