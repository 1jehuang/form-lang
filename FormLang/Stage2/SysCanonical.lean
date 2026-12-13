import FormLang.Stage2.Canonical
import FormLang.Stage2.SysCodegen

/-! Runtime canonicality check for one already loaded raw record. Registers
17..20 hold op,a,b,c. Only r23 changes (zero accepts, one rejects). Neither
input bounds nor the iteration over records is part of this operation. -/
namespace FormLang.Stage2.SysCanonical
open Isa SelfHost.Stage1 SysCodegen

-- A test reads an input register, never the status/scratch register.
private inductive Test where
  | result (status : Nat)
  | le (r : Fin 23) (k : Nat) (yes no : Test)

private def Test.eval (f : Nat → Nat) : Test → Nat
  | .result n => n
  | .le r k yes no => if f r ≤ k then yes.eval f else no.eval f

private def Test.emit : Test → Sys.Sys Unit
  | .result n => Sys.setImm (Sys.arg 23) n
  | .le r k yes no =>
    thenBlock (Sys.setImm (Sys.arg 23) k)
      (thenBlock (Sys.setSub (Sys.arg 23) (Sys.arg r) (Sys.arg 23))
        (Sys.ifZero (Sys.arg 23) yes.emit no.emit))

private def Test.code : Test → Stmt
  | .result n => .basic (.li 23 n)
  | .le r k yes no => .seq (.basic (.li 23 k))
      (.seq (.basic (.sub 23 r 23)) (.ifz 23 yes.code no.code))

private theorem Test.emits (t : Test) : Emits t.emit t.code := by
  induction t with
  | result => exact emit_ok _
  | le r k y n hy hn =>
    exact seq_ok (emit_ok _) (seq_ok (emit_ok _) (branch_ok (Sys.arg 23) hy hn))

private theorem Test.free (t : Test) : LoopFree t.code = true := by
  induction t <;> simp_all [code, LoopFree]

private theorem overwrite (f : Nat → Nat) (x y : Nat) :
    upd (upd f 23 x) 23 y = upd f 23 y := by
  funext i
  by_cases h : i = 23 <;> simp [upd, h]

private theorem Test.run (t : Test) (f mem : Nat → Nat) (x : Nat) :
    lrun t.code ⟨upd f 23 x, mem⟩ = ⟨upd f 23 (t.eval f), mem⟩ := by
  induction t generalizing x with
  | result => simp [code, eval, lrun, execB, overwrite]
  | le r k y n hy hn =>
    have hr : r.val ≠ 23 := Nat.ne_of_lt r.isLt
    simp only [code, eval, lrun, execB, overwrite, upd_apply, hr, ↓reduceIte,
      Nat.sub_eq_zero_iff_le, hy, hn]
    split <;> rfl

open Test in
private def record : Test :=
  let ok := result 0
  let bad := result 1
  let pad := le 20 0 ok bad
  let sign := fun s m => le s 0 ok (le s 1 (le m 0 bad ok) bad)
  le 17 0 pad <| le 17 2 ok <| le 17 4 pad <|
  le 17 5 (le 18 0 (le 19 0 pad bad) bad) <|
  le 17 6 (sign 19 20) <|
  le 17 7 (le 20 0 (sign 18 19) bad) <|
  le 17 9 (le 20 2 ok bad) bad

private theorem record_eval (f : Nat → Nat) :
    record.eval f = if PrefixCheck.canonical (f 17) (f 18) (f 19) (f 20) then 0 else 1 := by
  simp only [record, Test.eval, show (17 : Fin 23).val = 17 from rfl,
    show (18 : Fin 23).val = 18 from rfl, show (19 : Fin 23).val = 19 from rfl,
    show (20 : Fin 23).val = 20 from rfl]
  generalize f 17 = op, f 18 = a, f 19 = b, f 20 = c
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _+10 =>
    simp [PrefixCheck.canonical] <;> grind

/-- Sys guard for one raw instruction, including signed displacements and widths. -/
def check : Sys.Sys Unit := record.emit

theorem check_emits : Emits check (Sys.gen check) := by
  rw [show Sys.gen check = record.code from emits_gen record.emits 16]
  exact record.emits

theorem check_free : LoopFree (Sys.gen check) = true := by
  rw [show Sys.gen check = record.code from emits_gen record.emits 16]
  exact record.free

theorem check_run (st : MSt) :
    lrun (Sys.gen check) st = ⟨upd st.regs 23
      (if PrefixCheck.canonical (st.regs 17) (st.regs 18) (st.regs 19) (st.regs 20)
       then 0 else 1),st.mem⟩ := by
  rw [show Sys.gen check = record.code from emits_gen record.emits 16]
  have h := record.run st.regs st.mem (st.regs 23)
  have e : upd st.regs 23 (st.regs 23) = st.regs := by
    funext i
    by_cases hi : i = 23 <;> simp [upd, hi]
  rw [e, record_eval] at h
  exact h

theorem check_spec (st : MSt) :
    Runs (Sys.gen check) st fun out => out.mem = st.mem ∧
      out.regs = upd st.regs 23
        (if PrefixCheck.canonical (st.regs 17) (st.regs 18) (st.regs 19) (st.regs 20)
         then 0 else 1) := by
  apply Runs.lf check_free
  rw [check_run]
  exact ⟨rfl, rfl⟩

/-- Zero status means exactly a decoding with the original four-word encoding. -/
theorem check_roundtrip (st : MSt) :
    Runs (Sys.gen check) st fun out =>
      out.regs 23 = 0 ↔ ∃ i,
        decode1 (st.regs 17) (st.regs 18) (st.regs 19) (st.regs 20) = some i ∧
        encode i = [st.regs 17, st.regs 18, st.regs 19, st.regs 20] := by
  refine (check_spec st).mono fun out h => ?_
  rw [h.2, ← PrefixCheck.canonical_iff]
  simp [upd]

end FormLang.Stage2.SysCanonical
