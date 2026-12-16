import FormLang.Stage2.SimdGuestCode

/-! Prefix composition in the *one* resolved program. Overwriting a register
or storing a word is definitionally `NamedScalar.Line.eval`. The explicit
continuation for each control instruction is checked by `Label.anchor`. -/
namespace FormLang.Stage2.SimdGuest
open NamedControl

def setReg (s : St) (r : Fin 22) (v : Nat) : St :=
  {s with regs := fun i => if i = r then v else s.regs i}

def store (s : St) (p v : Nat) : St := {s with mem := Isa.upd s.mem p v}

def Run (p : Cursor) (s : St) (q : Cursor) (t : St) : Prop :=
  ∃ c, Path B.entry p s q t c

namespace Run
variable {p q r : Cursor} {s t u : St} {l : Label} {a : Test 22} {x : NamedParse.Bytes}
  {i : Fin 22} {addr e : NamedScalar.Expr 22 true}

theorem refl : Run p s p s := ⟨_, .refl⟩

theorem step {c} (one : Step B.entry p s q t c) (tail : Run q t r u) : Run p s r u := by
  obtain ⟨_, path⟩ := tail
  exact ⟨_, .step one path⟩

theorem trans (head : Run p s q t) (tail : Run q t r u) : Run p s r u := by
  obtain ⟨_, path⟩ := head
  induction path with
  | refl => exact tail
  | step h _ ih => exact step h (ih tail)

theorem assign (tail : Run p (setReg s i (e.eval s)) q t) :
    Run (.scalar (.assign i e) :: p) s q t := step .scalar tail

theorem store (tail : Run p (SimdGuest.store s (addr.eval s) (e.eval s)) q t) :
    Run (.scalar (.store addr e) :: p) s q t := step .scalar tail

theorem label (tail : Run p s q t) : Run (.label x :: p) s q t := step .label tail

theorem jump (tail : Run l.cursor s q t) : Run (.jump l.bytes :: p) s q t :=
  step (.jump l.anchor) tail

theorem yes (hit : a.holds s = true) (tail : Run l.cursor s q t) :
    Run (.branch a l.bytes :: p) s q t := step (.yes l.anchor hit) tail

theorem no (miss : a.holds s = false) (tail : Run p s q t) :
    Run (.branch a x :: p) s q t := step (.no miss) tail

end Run

end FormLang.Stage2.SimdGuest
