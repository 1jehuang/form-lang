import FormLang.Stage2.SafeLink

/-! Structural safety of the stackless Stage 1 prefix decoder. -/
namespace FormLang.Stage2.StageSafe
open Isa SelfHost SelfHost.Stage1 SafeLink

private theorem scanBody_ok {m r pe ne k s} (inv : ScanInv m r pe ne k s)
    (room : pe ≤ Resource.memoryEnd) (size : ne ≤ Resource.memoryEnd)
    (base : 0x1200 + k ≤ pe) (live : s.regs 3 ≠ 0) : OK scanBody s := by
  obtain ⟨ptr, count, pending, pfit, nfit, cfit⟩ := Resource.scan_cursors inv room size
  have read : s.regs 1 < Resource.memoryEnd := by omega
  obtain ⟨ts, hk, input, hc, _⟩ := inv
  cases ts with
  | nil => exact absurd hc live
  | cons p rest =>
    rw [serL_cons, At_append] at input
    have head := input.1
    rw [serL_cons, List.length_append] at hk
    have space : s.regs 1 + (ser p).length ≤ Resource.memoryEnd := by omega
    cases p with
    | asm D =>
      obtain ⟨twice, four, endp⟩ := Resource.asm_arithmetic space
      have small : Resource.memoryEnd < 2^63 := by decide
      simp only [ser, At_cons] at head
      simp [scanBody, OK, SafeAt, lrun, execB, ldI, li, addI, subI, head.1, head.2.1]
      omega
    | basic _ | seq _ _ | ifz _ _ _ | whilenz _ _ =>
      simp only [ser, List.cons_append, At_cons] at head
      simp [scanBody, OK, SafeAt, lrun, execB, ldI, li, addI, subI, head.1]
      omega

/-- With a fixed exclusive end, the remaining word count bounds the cursor
from below. Each scan step decreases the count, so the bound persists. -/
private theorem scan_loop {m r pe ne} (room : pe ≤ Resource.memoryEnd)
    (size : ne ≤ Resource.memoryEnd) (k : Nat) (s : MSt) (inv : ScanInv m r pe ne k s)
    (base : 0x1200 + k ≤ pe) :
    ∃ t, Run (.whilenz 3 scanBody) s t ∧ t.regs 1 = pe ∧ t.regs 2 = ne ∧
      t.mem = m ∧ ∀ i, 6 < i → t.regs i = r i := by
  induction k using Nat.strongRecOn generalizing s with
  | _ k ih =>
    by_cases hz : s.regs 3 = 0
    · obtain ⟨ts, hk, _, hc, ptr, len, mem, frame⟩ := inv
      have empty : ts = [] := List.length_eq_zero_iff.mp (hc.symm.trans hz)
      subst ts
      simp at hk len
      exact ⟨s, .w_z hz, by omega, len, mem, frame⟩
    · have body : Run scanBody s (lrun scanBody s) := .lf rfl (scanBody_ok inv room size base hz)
      obtain ⟨_, ev⟩ := body.eval
      obtain ⟨u, _, step, j, lt, next⟩ := scan_step _ _ _ _ _ _ inv hz
      have eq := (step.det ev).1
      subst u
      obtain ⟨t, tail, post⟩ := ih j lt _ next (by omega)
      exact ⟨t, .w_nz hz body tail, post⟩

/-- Decode within the input buffer and return both cursors, preserving memory
and the caller's registers above the scanner's scratch range. -/
theorem scan_safe (p : Stmt) (s : MSt) (input : At s.mem (s.regs 1) (ser p))
    (room : s.regs 1 + (ser p).length ≤ Resource.memoryEnd)
    (size : (compile p).length ≤ Resource.memoryEnd) (base : 0x1200 ≤ s.regs 1) :
    ∃ t, Run scan s t ∧ t.regs 1 = s.regs 1 + (ser p).length ∧
      t.regs 2 = (compile p).length ∧ t.mem = s.mem ∧ ∀ r, 6 < r → t.regs r = s.regs r := by
  let u := execB (.li 2 0) (execB (.li 3 1) s)
  have inv : ScanInv s.mem s.regs (s.regs 1 + (ser p).length) (compile p).length
      (ser p).length u := by
    refine ⟨[p], by simp, by simpa [u, execB] using input, rfl, rfl, ?_, rfl, ?_⟩
    · simp [u, execB]
    · intro i hi
      simp [u, execB, show i ≠ 2 by omega, show i ≠ 3 by omega]
  obtain ⟨t, loop, post⟩ := scan_loop room size _ _ inv (Nat.add_le_add_right base _)
  exact ⟨t, .seq (.basic trivial) (.seq (.basic trivial) loop), post⟩

end FormLang.Stage2.StageSafe
