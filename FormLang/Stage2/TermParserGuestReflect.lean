import FormLang.Stage2.TermParserGuestContracts
import FormLang.Stage2.TermParserGuestReflectHeader
import FormLang.Stage2.TermParserGuestReflectRows

/-!
# Reflection in the slot 10 guest

The proof starts at the actual `reflect` branch with the grammar's
successful run and a raw `Copied` snapshot. The count and every field
are guest loads. Success discharges the local budget tests. The resulting
words are `TermQuote.expand`, not an assumed well-formed encoding.

This cut does not identify the original snapshot packet or lift native
instructions to `Success`. Those are separate obligations of the caller.
-/
namespace FormLang.Stage2.TermParserGuest
open TermQuote SelfHost

namespace Reflection

private theorem actions {s a u : St} {snap : Snapshot} {i : Nat}
    (sel : Selected s a snap i) (ok : Success B.fold_start a u) (ready : Ready snap i)
    (status : s.mem 524286 ≠ 0) (cap : s.regs R.budget ≤ 524288)
    (pos : s.regs R.out = 1048577 + 2*s.regs R.n) :
    ∃ t, Success afterWrap t u ∧ Inv a (emit (width i) (rows snap i)) t ∧
      t.regs R.n = s.regs R.n + count (width i) (rows snap i) ∧
      t.regs R.n ≤ s.regs R.budget := by
  have widthEq : a.regs R.width = width i := sel.regs.width
  have wide : 0 < a.regs R.width := widthEq.symm ▸ width_pos i
  have sizes : ∀ r ∈ rows snap i, r.length = a.regs R.width := by
    rw [widthEq]; exact ready.rows_exact.2
  have large : 8000000 ≤ a.regs R.base := by
    rw [show a.regs R.base = base i from sel.regs.base]
    unfold base; split <;> first | decide | split <;> decide
  obtain ⟨r,next,inv,pc,n,credit⟩ := open_fold sel ok status cap pos
  have data : At a.mem (a.regs R.base + r.regs R.pc) (rows snap i).flatten := by
    rw [pc,Nat.add_zero]; exact sel.input
  obtain ⟨v,stop,body,endpc,total,bound⟩ := run_rows inv next credit large wide ready.nonempty
    sizes ready.fits data (by rw [pc,Nat.zero_add,sel.count])
  obtain ⟨t,done,post,final⟩ := run_footer body stop wide ready.nonempty
    (sel.count.trans (pc_end sizes)) endpc
  rw [emit_eq i ready.rows_exact.2]
  refine ⟨t,done,post,?_,?_⟩
  · rw [final,total,n,sel.n,widthEq,count]
    simp only [Nat.add_assoc]
  · rw [final,← show a.regs R.budget = s.regs R.budget from sel.regs.budget]
    exact bound

end Reflection

open Reflection

/-- Recover the exact reflected actions, frame, and continuation from the
actual successful guest execution, including the zero-field shortcut. -/
theorem reflect : Reflect := by
  intro s u snap i ok status cap pos arg copy
  obtain ⟨a,entry,sel⟩ := start ok arg copy
  obtain ⟨v,tail,inv,n,bound⟩ := actions sel entry copy.ready status cap pos
  let t := setReg (setReg v R.tok (v.regs R.tok+3)) R.tmp 0
  have path : Run afterWrap v B.after_atom t := .assign (.assign (.jump .refl))
  have expanded : expand snap i = some (emit (width i) (rows snap i)) :=
    expand_emit_iff.mpr ⟨copy.ready,rfl⟩
  have same := sel.regs.trans inv.toKeep
  refine ⟨t,_,tail.after path,expanded,?_,same.budget,same.globals,same.decl,same.name,
    same.stack,same.scope,same.peak,same.app,congrArg (·+3) same.tok,rfl,?_,bound,?_,?_⟩
  · rw [← sel.out]; exact inv.data
  · rw [expand_length expanded,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact n
  · rw [← sel.out]; exact inv.out
  · intro k saved bits outside
    rw [← sel.out] at outside
    exact (inv.frame k bits outside).trans (sel.frame k saved)

end FormLang.Stage2.TermParserGuest
