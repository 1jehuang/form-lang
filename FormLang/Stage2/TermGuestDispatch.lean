import FormLang.Stage2.TermGuestEntry

/-!
# Per-pair fetch and verdict stores

The continuation-stack guard precedes even `finish`. The two operand
loads use the old pc. Instructions 0..2 can have nonzero operands. The
fallthrough to `commit` is limited to opcodes 7 and 8 with operand zero.
-/
namespace FormLang.Stage2.TermGuest
open TermHeap TermMemo

variable {s t : St} {w : World} {r : Regs} {pc stop fuel : Nat}

def writeOut (s : St) (count flag : Nat) := store (store s 524286 count) 524287 flag

theorem reject_run (s : St) : Run B.reject s [] (writeOut s (s.regs R.globals+1) 0) :=
  .store (.store (.label .refl))

theorem finish_run (s : St) : Run B.finish s B.reject s ∨
    s.regs R.globals ≠ 0 ∧ s.regs R.ctx = 50000 ∧ s.regs R.sp = 100000 ∧
      Run B.finish s [] (writeOut s (s.regs R.globals) 1) := by
  by_cases none : s.regs R.globals = 0
  · exact .inl (.yes (decide_eq_true none) .refl)
  by_cases ctx : s.regs R.ctx ≠ 50000
  · exact .inl (.no (decide_eq_false none) (.yes (decide_eq_true ctx) .refl))
  by_cases sp : s.regs R.sp ≠ 100000
  · exact .inl (.no (decide_eq_false none) (.no (decide_eq_false ctx) (.yes (decide_eq_true sp) .refl)))
  exact .inr ⟨none, by omega, by omega, .no (decide_eq_false none)
    (.no (decide_eq_false ctx) (.no (decide_eq_false sp) (.store (.store (.jump .refl)))))⟩

def fetched (s : St) : St :=
  let p := s.regs R.pc
  setReg (setReg (setReg s R.op (s.mem p)) R.arg (s.mem (p+1))) R.pc (p+2)

/-- These paths also characterize malformed read states outside the loop
invariant. The watermark check does not apply at end of frame. -/
theorem read_run (s : St) : Run B.read s
    (if s.regs R.k ≠ 1600000 then B.reject else if s.regs R.pc = s.regs R.endPC then B.finish
      else if s.regs R.sp > 524282 then B.reject else B.dispatch)
    (if s.regs R.k = 1600000 ∧ s.regs R.pc ≠ s.regs R.endPC ∧ s.regs R.sp ≤ 524282 then
      fetched s else s) := by
  split
  · rename_i bad
    rw [ite_eq_right (fun h => bad h.1)]
    exact .yes (decide_eq_true bad) .refl
  rename_i k
  refine .no (decide_eq_false k) ?_
  split
  · rename_i done
    rw [ite_eq_right (fun h => h.2.1 done)]
    exact .yes (decide_eq_true done) .refl
  rename_i more
  refine .no (decide_eq_false more) ?_
  split
  · rename_i hi
    rw [ite_eq_right (fun h => Nat.not_lt.mpr h.2.2 hi)]
    exact .yes (decide_eq_true hi) .refl
  rename_i ok
  rw [ite_eq_left (show s.regs R.k = 1600000 ∧ s.regs R.pc ≠ s.regs R.endPC ∧
    s.regs R.sp ≤ 524282 from ⟨by omega,more,Nat.le_of_not_lt ok⟩)]
  exact .no (decide_eq_false ok) (.assign (.assign (.assign .refl)))

def destination (op arg : Nat) : Cursor :=
  if op = 0 then B.univ else if op = 1 then B.localVar else if op = 2 then B.globalVar else
  if arg ≠ 0 then B.reject else if op = 3 then B.openBinder else if op ≤ 5 then B.closeBinder else
  if op = 6 then B.app else if op > 8 then B.reject else B.commit

private theorem choose {a : NamedControl.Test 21} {l : Label} {p q : Cursor}
    (test : Prop) [Decidable test] (eq : a.holds s = decide test) (miss : Run p s q s) :
    Run (.branch a l.bytes :: p) s (if test then l.cursor else q) s := by
  split
  · rename_i hit; exact .yes (eq.trans (decide_eq_true hit)) .refl
  · rename_i no; exact .no (eq.trans (decide_eq_false no)) miss

theorem dispatch_run (s : St) :
    Run B.dispatch s (destination (s.regs R.op) (s.regs R.arg)) s := by
  let op := s.regs R.op
  exact choose (op = 0) rfl (choose (op = 1) rfl (choose (op = 2) rfl
    (choose (s.regs R.arg ≠ 0) rfl (choose (op = 3) rfl (choose (op ≤ 5) rfl
    (choose (op = 6) rfl (choose (op > 8) rfl .refl)))))))

/-- This is a real fetch in the current world. Agreement with the original
frame is derived separately, across every previous action and collection. -/
theorem AtRead.pair (h : AtRead s w r pc stop fuel) (more : pc ≠ stop) (ok : r.sp ≤ 524282) :
    Run B.read s B.dispatch (fetched s) ∧
    AtRead (fetched s) w r (pc+2) stop fuel ∧
    (fetched s).regs R.op = w.mem pc ∧ (fetched s).regs R.arg = w.mem (pc+1) := by
  have next := read_run s
  simp only [h.k, h.pc, h.stop, h.sp, ne_eq, not_true_eq_false, more, Nat.not_lt.mpr ok,
    not_false_eq_true, ok, true_and, ↓reduceIte] at next
  refine ⟨next, ⟨⟨h.mem,h.heap,h.slots⟩,h.globals,h.ctx,h.floor,h.sp,?_,h.stop,h.fuel,h.k⟩,?_,?_⟩
  · exact congrArg (·+2) h.pc
  · change s.mem (s.regs R.pc) = _
    rw [h.pc,h.mem]
  · change s.mem (s.regs R.pc+1) = _
    rw [h.pc,h.mem]

/-- A successful finish stores exactly the two physical words appearing
in `TermHeap.Accept`. Rejection uses the next one-based number. -/
theorem AtRead.finish (h : AtRead s w r stop stop fuel) : Run B.read s B.reject s ∨
    r.globals ≠ 0 ∧ r.ctx = 50000 ∧ r.sp = 100000 ∧
      ∃ t, Run B.read s [] t ∧ t.mem = (put2 w 524286 r.globals 1).mem := by
  have run : Run B.read s B.finish s := .no (decide_eq_false (fun ne => ne h.k))
    (.yes (decide_eq_true (h.pc.trans h.stop.symm)) .refl)
  rcases finish_run s with bad|⟨nz,ctx,sp,pass⟩
  · exact .inl (run.trans bad)
  rw [h.globals] at nz
  refine .inr ⟨nz,h.ctx.symm.trans ctx,h.sp.symm.trans sp,_,run.trans pass,?_⟩
  change Isa.upd (Isa.upd s.mem 524286 (s.regs R.globals)) 524287 1 = _
  rw [h.mem,h.globals]; rfl

end FormLang.Stage2.TermGuest
