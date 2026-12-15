import FormLang.Stage2.ResourceStack
import FormLang.Stage2.ScanSafe
import FormLang.Stage2.CopySafe

namespace FormLang.Stage2.StageSafe
open Isa SelfHost SelfHost.Stage1 SafeLink Resource

private def prepare :=
  li 5 OUT ⨾ addI 20 1 5 ⨾ addI 6 2 2 ⨾ addI 6 6 6 ⨾ addI 20 20 6 ⨾
  li 5 IN ⨾ subI 3 1 5 ⨾ li 1 IN ⨾ li 4 0 ⨾ addI 9 20 4

/-- The safe copy and the disjoint-buffer specification describe the same
execution. Its end cursor is exactly the base of the new work stack. -/
private theorem copy_scratch (p : Stmt) (a : MSt) (input : At a.mem IN (ser p))
    (src : a.regs 1 = IN) (count : a.regs 3 = (ser p).length)
    (base : a.regs 20 = copyBase p) (dst : a.regs 9 = copyBase p)
    (room : stackBase p ≤ memoryEnd) :
    ∃ t, Run copy a t ∧ t.regs 9 = stackBase p ∧ t.regs 20 = copyBase p ∧
      At t.mem (copyBase p) (ser p) := by
  unfold stackBase copyBase at room
  have inBase : 0x1200 ≤ IN := by decide
  obtain ⟨t, run⟩ := copy_safe a (by omega) (by rw [count, dst]; exact room)
    (by omega) (by rw [dst]; unfold copyBase; omega)
  obtain ⟨_, ev⟩ := run.eval
  have spec : Runs copy a fun u => u.regs 9 = stackBase p ∧ u.regs 20 = copyBase p ∧
      At u.mem (copyBase p) (ser p) := by
    apply copy_spec (ser p) a (by rw [src]; exact input) count
    · right; rw [src, dst]; unfold copyBase; omega
    intro u _ h9 hat _ regs
    rw [dst] at h9 hat
    exact ⟨h9, (regs 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans base, hat⟩
  obtain ⟨u, _, eval, post⟩ := spec
  exact ⟨t, run, (eval.det ev).1 ▸ post⟩

private theorem scratch (p : Stmt) (s : MSt) (input : At s.mem IN (ser p))
    (endPos : s.regs 1 = IN + (ser p).length) (size : s.regs 2 = (compile p).length)
    (room : stackBase p ≤ memoryEnd) :
    ∃ t, Run prepare s (lrun prepare s) ∧ Run copy (lrun prepare s) t ∧
      t.regs 9 = stackBase p ∧ t.regs 20 = copyBase p ∧ At t.mem (copyBase p) (ser p) := by
  have fit : memoryEnd < 2^64 := by decide
  unfold stackBase copyBase at room
  have setup : Run prepare s (lrun prepare s) := by
    apply Run.lf rfl
    simp [prepare, OK, SafeAt, li, addI, subI, lrun, execB]
    omega
  let a := lrun prepare s
  have src : a.regs 1 = IN := by unfold a prepare; lsimp
  have count : a.regs 3 = (ser p).length := by
    unfold a prepare
    lsimp
    omega
  have base : a.regs 20 = copyBase p := by
    unfold a prepare copyBase
    lsimp
    omega
  have dst : a.regs 9 = copyBase p := by
    unfold a prepare copyBase
    lsimp
    omega
  have data : At a.mem IN (ser p) := by unfold a prepare; lsimp; exact input
  obtain ⟨t, run, post⟩ := copy_scratch p a data src count base dst room
  exact ⟨t, setup, run, post⟩

private def seed :=
  li 4 0 ⨾ addI 10 9 4 ⨾ addI 8 9 4 ⨾ push 0 20 20 ⨾ li 9 OUT ⨾ subI 19 8 10

private theorem seed_safe (s : MSt) (space : s.regs 9 + 3 ≤ memoryEnd) (base : 0x1200 ≤ s.regs 9) :
    Run seed s (lrun seed s) := by
  have fit : memoryEnd < 2^64 := by decide
  apply Run.lf rfl
  simp [seed, push, OK, SafeAt, li, stI, addI, subI, lrun, execB]
  omega

/-- The initial scan, scratch copy and first push safely establish the work
loop's invariant from the serialized input and its stack high-water bound. -/
theorem stage1_safe (p : Stmt) (s : MSt) (input : At s.mem IN (ser p))
    (room : stackEnd p + 9 ≤ memoryEnd)
    (work_safe : ∀ {ctx : Ctx} {n : Nat} {s : MSt}, Inv ctx n s →
      ctx.SB + 3*n + 9 ≤ memoryEnd → ∃ t, Run (.whilenz 19 mainBody) s t ∧
        At t.mem OUT ctx.tot ∧ t.regs 9 = OUT + ctx.tot.length) :
    ∃ t, Run stage1 s t ∧ At t.mem OUT (assemble (compile p)) ∧
      t.regs 9 = OUT + (assemble (compile p)).length := by
  have limit : stackBase p + 9 ≤ memoryEnd := by unfold stackEnd at room; omega
  have span := limit
  unfold stackBase copyBase at span
  have inBase : 0x1200 ≤ IN := by decide
  obtain ⟨a, scanned, pos, size, mem, _⟩ := scan_safe p (lrun (li 1 IN) s) input
    (by change IN + _ ≤ _; omega) (by omega) inBase
  obtain ⟨b, prep, cp, top, base, data⟩ := scratch p a (by rw [mem]; exact input) pos size (by omega)
  have spBase : 0x1200 ≤ b.regs 9 := by rw [top]; unfold stackBase copyBase; omega
  obtain ⟨t, loop, post⟩ := work_safe (seed_inv top base data) room
  exact ⟨t, .seq (.basic trivial) (.seq scanned (.seq prep (.seq cp
      (.seq (seed_safe b (by omega) spBase) loop)))), post⟩

end FormLang.Stage2.StageSafe
