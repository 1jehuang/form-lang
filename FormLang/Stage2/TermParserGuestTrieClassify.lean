import FormLang.Stage2.TermParserGuestTrieKey
import FormLang.Stage2.TermParserGuestTrieSuffix

/-! Run the guarded eight-way dispatch and the `type_suffix` fallback.
The derived result selects a real `emit_token` or `invalid` path. -/
namespace FormLang.Stage2.TermParserGuest.Trie
open SelfHost SelfHost.Stage1
open TermSource (Bytes Tag letter classify)

variable {s : St} {a : Table} {w : Bytes}

/-- A key miss does not emit a token yet. -/
private def Fast (p : Cursor) (s : St) (a : Table) : Option Tag → Prop
  | none => Run p s B.type_suffix s
  | some tag => Verdict p s a (some tag)

private theorem Fast.prepend {p q : Cursor} {r : Option Tag}
    (run : Run p s q s) (tail : Fast q s a r) : Fast p s a r := by
  cases r with
  | none => exact run.trans tail
  | some tag => exact Verdict.prepend (a := a) (r := some tag) run .refl rfl tail

private theorem Fast.test {p : Cursor} {l : Label} {k : Fin (2^64)} {tag : Tag} {r : Option Tag}
    (hit : Verdict l.cursor s a (some tag)) (rest : Fast p s a r) :
    Fast (.branch ⟨.reg R.key,.eq,.lit k⟩ l.bytes :: p) s a
      (if s.regs R.key = k.val then some tag else r) := by
  by_cases eq : s.regs R.key = k.val
  · rw [ite_eq_left eq]
    exact Fast.prepend (.yes (decide_eq_true eq) .refl) hit
  rw [ite_eq_right eq]
  exact Fast.prepend (.no (decide_eq_false eq) .refl) rest

private theorem code (s : St) (v : Nat) : Quiet s (setReg s R.tag v) :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem sort (s : St) (v : Nat) : Quiet s (setReg (setReg s R.tag 2) R.val v) :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private theorem tests (s : St) (a : Table) :
    Fast (B.classify.drop 3) s a (dispatchKey (s.regs R.key)) := by
  unfold dispatchKey
  refine Fast.test ⟨_,.assign (.jump .refl),code s 7,rfl,trivial,rfl⟩ ?_
  refine Fast.test ⟨_,.assign (.jump .refl),code s 8,rfl,trivial,rfl⟩ ?_
  refine Fast.test ⟨_,.assign (.jump .refl),code s 9,rfl,trivial,rfl⟩ ?_
  refine Fast.test ⟨_,.assign (.jump .refl),code s 11,rfl,trivial,rfl⟩ ?_
  refine Fast.test ⟨_,.assign (.jump .refl),code s 4,rfl,trivial,rfl⟩ ?_
  refine Fast.test ⟨_,.assign (.jump .refl),code s 5,rfl,trivial,rfl⟩ ?_
  refine Fast.test ⟨_,.assign (.assign (.jump .refl)),sort s 0,rfl,rfl,rfl⟩ ?_
  refine Fast.test ⟨_,.assign (.assign (.jump .refl)),sort s 1,rfl,rfl,rfl⟩ ?_
  exact Run.label .refl

private theorem guarded_tests (a : Table) (n : s.regs R.n = w.length)
    (key : s.regs R.key = radix w % 2^64) : Fast (B.classify.drop 2) s a (dispatchKey (guarded w)) := by
  unfold guarded
  rw [← n,← key]
  by_cases long : s.regs R.n > 7
  · rw [ite_eq_left long]; exact Run.yes (decide_eq_true long) .refl
  rw [ite_eq_right long]
  exact Fast.prepend (.no (decide_eq_false long) .refl) (tests s a)

/-- Exact classifier for any interned, nontruncated sequence of letters.
No successful-execution hypothesis is needed, including for rejected sorts. -/
theorem classify_run (valid : a.valid w) (val : s.regs R.val = a.addr w)
    (key : s.regs R.key = radix w % 2^64) (pc : s.regs R.pc = s.regs R.start + w.length)
    (data : At s.mem (s.regs R.start) w) (all : ∀ c ∈ w, letter c = true) :
    Verdict B.classify s a (classify w) := by
  let x := setReg (setReg s R.tag 1) R.n (s.regs R.pc - s.regs R.start)
  have start : Run B.classify s (B.classify.drop 2) x := .assign (.assign .refl)
  have n : x.regs R.n = w.length := by change s.regs R.pc - s.regs R.start = _; omega
  refine Verdict.prepend start ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ rfl ?_
  have path := guarded_tests a n key
  have spec := dispatchKey_spec all
  cases eq : dispatchKey (guarded w) with
  | none =>
    rw [eq] at path spec
    exact Verdict.prepend path .refl rfl (type_suffix valid val rfl n pc data spec.1 spec.2)
  | some tag =>
    rw [eq] at path spec
    rw [show classify w = some tag from spec]
    exact path

end FormLang.Stage2.TermParserGuest.Trie
