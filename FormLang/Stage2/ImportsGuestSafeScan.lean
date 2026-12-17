import FormLang.Stage2.ImportsGuestSafeHeap

/-!
# Read-only scan of a logical source row

The end of the last nonblank span must itself be preceded by a nonblank
character. When the first split differs from that end, a whitespace cell
lies strictly between the two words. These facts bound the unchecked
`skip` loop, including lines ending directly at the source terminator.
-/
namespace FormLang.Stage2.ImportsGuest.Safety

def Stable (s t : St) :=
  t.mem = s.mem ∧ t.regs R.heap = s.regs R.heap ∧ t.regs R.limit = s.regs R.limit ∧
  t.regs R.out = s.regs R.out ∧ t.regs R.requests = s.regs R.requests ∧
  t.regs R.sp = s.regs R.sp ∧ t.regs R.line = s.regs R.p

def Solid (c : Nat) := c ≠ 32 ∧ (c < 9 ∨ 13 < c)

structure Mark (s t : St) (e : Nat) : Prop where
  stable : Stable s t
  lo : s.regs R.p ≤ t.regs R.p
  hi : t.regs R.p ≤ e
  stop : t.regs R.stop ≤ t.regs R.p
  word : t.regs R.start ≠ 0 → s.regs R.p ≤ t.regs R.start ∧ t.regs R.start < t.regs R.stop ∧
    Solid (s.mem (t.regs R.stop - 1))
  gap : t.regs R.split = 0 ∨ t.regs R.split + 1 < t.regs R.stop ∨
    t.regs R.split = t.regs R.stop ∧ t.regs R.stop < t.regs R.p

structure Row (s t : St) (e : Nat) : Prop extends Mark s t e where
  moved : s.regs R.p < t.regs R.p
  pad : t.regs R.stop < t.regs R.p ∨ t.regs R.p = e

variable {s t : St} {e : Nat}

private def readByte (t : St) := setReg t R.ch (t.mem (t.regs R.p))
private def inc (t : St) := setReg (readByte t) R.p (t.regs R.p + 1)

private theorem Mark.next (a : Mark s t e) (lt : t.regs R.p < e) : Row s (inc t) e := by
  have := a.lo; have := a.stop
  have gap : t.regs R.split = 0 ∨ t.regs R.split + 1 < t.regs R.stop ∨
      t.regs R.split = t.regs R.stop ∧ t.regs R.stop < t.regs R.p + 1 := by
    have := a.gap; omega
  exact ⟨⟨a.stable,Nat.le_succ_of_le a.lo,lt,Nat.le_succ_of_le a.stop,a.word,gap⟩,
    Nat.lt_succ_of_le a.lo,.inl (Nat.lt_succ_of_le a.stop)⟩

private theorem comment (text : Text s.mem (s.regs R.p) e (s.regs R.limit)) (a : Row s t e)
    (tail : ∀ {u}, Row s u e → Guard B.classify u) : Guard B.comment t := by
  induction fuel : e - t.regs R.p using Nat.strongRecOn generalizing t with
  | ind fuel ih =>
    have bound := text.range
    have hi := a.hi
    refine .assign (by import_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_)
    · exact fun _ => tail (u := readByte t) ⟨⟨a.stable,a.lo,a.hi,a.stop,a.word,a.gap⟩,a.moved,a.pad⟩
    intro nz
    have live : t.mem (t.regs R.p) ≠ 0 := of_decide_eq_false nz
    rw [a.stable.1] at live
    have lt : t.regs R.p < e := Nat.lt_of_le_of_ne hi (fun eq => live (eq ▸ text.zero))
    have next := a.toMark.next lt
    refine .assign (by import_bounds) (.branch ⟨trivial,trivial⟩ (fun _ => tail next) ?_)
    exact fun _ => .branch ⟨trivial,trivial⟩ (fun _ => ih (e - (t.regs R.p+1)) (by omega) next rfl)
      (fun _ => .label (tail next))

private theorem space (a : Row s t e) (lt : t.regs R.stop < t.regs R.p)
    (tail : ∀ {u}, Mark s u e → u.regs R.p = t.regs R.p → Guard B.scan u) : Guard B.space t := by
  refine .branch ⟨trivial,trivial⟩ (fun _ => tail a.toMark rfl) ?_
  exact fun _ => .assign trivial (.jump (tail ⟨a.stable,a.lo,a.hi,a.stop,a.word,.inr (.inr ⟨rfl,lt⟩)⟩ rfl))

private theorem content (a : Row s t e) (lt : t.regs R.stop < t.regs R.p)
    (gap : t.regs R.split = 0 ∨ t.regs R.split + 1 < t.regs R.p)
    (solid : Solid (s.mem (t.regs R.p - 1)))
    (tail : ∀ {u}, Mark s u e → u.regs R.p = t.regs R.p → Guard B.scan u) : Guard B.content t := by
  have advance := a.moved
  refine .branch ⟨trivial,trivial⟩ ?_ ?_
  · intro nz
    have word := a.word (of_decide_eq_true nz)
    exact .assign trivial (.jump (tail ⟨a.stable,a.lo,a.hi,Nat.le_refl _,
      fun _ => ⟨word.1,Nat.lt_trans word.2.1 lt,solid⟩,gap.imp_right .inl⟩ rfl))
  intro _
  have low : s.regs R.p ≤ t.regs R.p - 1 := by omega
  have high : t.regs R.p - 1 < t.regs R.p := by omega
  exact .assign (by import_bounds) (.label (.assign trivial (.jump (tail ⟨a.stable,a.lo,a.hi,
    Nat.le_refl _,fun _ => ⟨low,high,solid⟩,gap.imp_right .inl⟩ rfl))))

private theorem choose (t : St) (ws : Guard B.space t)
    (body : Solid (t.regs R.ch) → Guard B.content t) : Guard (B.scan.drop 6) t := by
  refine .branch ⟨trivial,trivial⟩ (fun _ => ws) ?_
  intro ne
  have notSpace : t.regs R.ch ≠ 32 := of_decide_eq_false ne
  refine .branch ⟨trivial,trivial⟩ (fun lt => body ⟨notSpace,.inl (of_decide_eq_true lt)⟩) ?_
  exact fun _ => .branch ⟨trivial,trivial⟩ (fun _ => ws)
    (fun hi => .label (body ⟨notSpace,.inr (Nat.lt_of_not_ge (of_decide_eq_false hi))⟩))

private theorem scan (text : Text s.mem (s.regs R.p) e (s.regs R.limit)) (live : s.regs R.p < e)
    (a : Mark s t e) (tail : ∀ {u}, Row s u e → Guard B.classify u) : Guard B.scan t := by
  induction fuel : e - t.regs R.p using Nat.strongRecOn generalizing t with
  | ind fuel ih =>
    have bound := text.range
    have hi := a.hi
    refine .assign (by import_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_)
    · intro zero
      have nul : t.mem (t.regs R.p) = 0 := of_decide_eq_true zero
      rw [a.stable.1] at nul
      have eq : t.regs R.p = e := Nat.le_antisymm hi (Nat.le_of_not_gt (fun lt => text.live _ a.lo lt nul))
      exact tail (u := readByte t) ⟨⟨a.stable,a.lo,a.hi,a.stop,a.word,a.gap⟩,by rw [←eq] at live; exact live,.inr eq⟩
    intro nz
    have data : t.mem (t.regs R.p) ≠ 0 := of_decide_eq_false nz
    rw [a.stable.1] at data
    have lt : t.regs R.p < e := Nat.lt_of_le_of_ne hi (fun eq => data (eq ▸ text.zero))
    have next := a.next lt
    have stop : (inc t).regs R.stop < (inc t).regs R.p := Nat.lt_succ_of_le a.stop
    refine .assign (by import_bounds) ?_
    iterate 2 refine .branch ⟨trivial,trivial⟩ (fun _ => tail next) (fun _ => ?_)
    refine .branch ⟨trivial,trivial⟩ (fun _ => comment text next tail) ?_
    have loop : ∀ {u}, Mark s u e → u.regs R.p = (inc t).regs R.p → Guard B.scan u := by
      intro u step eq
      exact ih (e - (t.regs R.p+1)) (by omega) step (congrArg (e - ·) eq)
    have gap : t.regs R.split = 0 ∨ t.regs R.split + 1 < t.regs R.p + 1 := by
      have := a.gap; have := a.stop; omega
    refine fun _ => choose (inc t) (space next stop loop) (fun solid => content next stop gap ?_ loop)
    change Solid (s.mem (t.regs R.p + 1 - 1))
    rw [Nat.add_sub_cancel,←a.stable.1]; exact solid

theorem row (text : Text s.mem (s.regs R.p) e (s.regs R.limit)) (live : s.regs R.p < e)
    (tail : ∀ {u}, Row s u e → Guard B.classify u) : Guard (B.next_line.drop 1) s := by
  iterate 4 refine .assign trivial ?_
  refine .label (scan text live ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,Nat.le_refl _,Nat.le_of_lt live,
    Nat.zero_le _,?_,.inl rfl⟩ tail)
  exact fun bad => False.elim (bad rfl)

end FormLang.Stage2.ImportsGuest.Safety
