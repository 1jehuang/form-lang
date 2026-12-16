import FormLang.Stage2.TermParserGuestTrieLookup

/-! Numeric `Type` suffixes. The guest first scans *all* digits, then
checks the length, leading zero and range. A rejected number really reaches
`invalid`, not a token with an arbitrary argument. -/
namespace FormLang.Stage2.TermParserGuest.Trie
open SelfHost SelfHost.Stage1
open TermSource (Bytes Tag digit typeLevel suffixValue)

structure Quiet (s t : St) : Prop where
  saved : Saved s t
  mem : t.mem = s.mem
  heap : t.regs R.heap = s.regs R.heap
  pc : t.regs R.pc = s.regs R.pc

/-- The grammar ignores the value cell of non-sort keywords. The guest
nevertheless leaves their full spelling's trie pointer in that cell. -/
def operand (addr : Nat) : Tag → Nat
  | .sort n => n
  | _ => addr

structure Marked (s t : St) (a : Table) (tag : Tag) : Prop extends Quiet s t where
  code : t.regs R.tag = tagCode tag
  arg : Arg a tag (t.regs R.val)
  payload : t.regs R.val = operand (s.regs R.val) tag

/-- Both classifier outcomes, including the rejection path. -/
def Verdict (p : Cursor) (s : St) (a : Table) : Option Tag → Prop
  | none => ∃ t, Run p s B.invalid t ∧ t.mem = s.mem
  | some tag => ∃ t, Run p s B.emit_token t ∧ Marked s t a tag

variable {s t u : St} {p q : Cursor} {a : Table} {r : Option Tag} {d e : Nat} {ds : Bytes}

theorem Quiet.refl : Quiet s s := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem Quiet.trans (l : Quiet s t) (k : Quiet t u) : Quiet s u :=
  ⟨l.saved.trans k.saved,k.mem.trans l.mem,k.heap.trans l.heap,k.pc.trans l.pc⟩

theorem Verdict.prepend (path : Run p s q t) (keep : Quiet s t)
    (same : r.map (operand (t.regs R.val)) = r.map (operand (s.regs R.val))) (tail : Verdict q t a r) :
    Verdict p s a r := by
  cases r with
  | none =>
    obtain ⟨v,run,mem⟩ := tail
    exact ⟨v,path.trans run,mem.trans keep.mem⟩
  | some tag =>
    obtain ⟨v,run,done⟩ := tail
    exact ⟨v,path.trans run,keep.trans done.toQuiet,done.code,done.arg,
      done.payload.trans (Option.some.inj same)⟩

private def raised (s : St) := setReg (setReg s R.val (s.regs R.val + 1)) R.tag 2

private theorem level (s : St) (a : Table) : Verdict B.level s a (some (.sort (s.regs R.val + 1))) :=
  ⟨raised s,.assign (.assign (.jump .refl)),⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

private def tens (s : St) :=
  let x := setReg s R.tmp (s.regs R.val + s.regs R.val)
  let y := setReg x R.tmp (x.regs R.tmp + x.regs R.tmp)
  let z := setReg y R.tmp (y.regs R.tmp + y.regs R.tmp)
  setReg z R.val (z.regs R.tmp + s.regs R.val + s.regs R.val + s.mem (s.regs R.start+5) - 48)

private theorem twoDigits (a : Table) (n : s.regs R.n = 6) (first : s.regs R.val = d-48)
    (second : s.mem (s.regs R.start+5) = e) (lo : 48 ≤ e) :
    Verdict (B.type_number.drop 3) s a
      (if suffixValue [d,e] ≤ 30 then some (.sort (suffixValue [d,e]+1)) else none) := by
  have step : Run (B.type_number.drop 3) s (B.type_number.drop 8) (tens s) :=
    .no (decide_eq_false (show s.regs R.n ≠ 5 by omega)) (.assign (.assign (.assign (.assign .refl))))
  have val : (tens s).regs R.val = suffixValue [d,e] := by
    simp only [tens,setReg,↓reduceIte,second,first,suffixValue,List.foldl_cons,List.foldl_nil]
    omega
  have keep : Quiet s (tens s) := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  refine Verdict.prepend step keep (by split <;> rfl) ?_
  rw [← val]
  split
  · rename_i good
    have path : Run (B.type_number.drop 8) (tens s) B.level (tens s) :=
      .no (decide_eq_false (Nat.not_lt.mpr good)) (.label .refl)
    exact Verdict.prepend path .refl rfl (level _ _)
  · rename_i bad
    exact ⟨tens s,.yes (decide_eq_true (Nat.lt_of_not_ge bad)) .refl,rfl⟩

/-- The post-scan number block, for any nonempty sequence of digits. -/
theorem type_number (a : Table) (data : At s.mem (s.regs R.start+4) (d :: ds))
    (n : s.regs R.n = ds.length + 5) (digits : ∀ x ∈ d :: ds, digit x = true) :
    Verdict B.type_number s a (typeLevel (d :: ds)) := by
  by_cases long : 6 < s.regs R.n
  · have bad : typeLevel (d :: ds) = none := by
      simp [typeLevel,show ¬ds.length + 1 ≤ 2 by omega]
    rw [bad]; exact ⟨s,.yes (decide_eq_true long) .refl,rfl⟩
  obtain ⟨read,tail⟩ := At_cons.mp data
  by_cases zero : d = 48
  · have bad : typeLevel (d :: ds) = none := by simp [typeLevel,zero]
    rw [bad]; exact ⟨s,.no (decide_eq_false long) (.yes (decide_eq_true (read.trans zero)) .refl),rfl⟩
  let x := setReg s R.val (s.mem (s.regs R.start+4) - 48)
  have start : Run B.type_number s (B.type_number.drop 3) x :=
    .no (decide_eq_false long) (.no (decide_eq_false (show s.mem (s.regs R.start+4) ≠ 48 by
      rw [read]; exact zero)) (.assign .refl))
  have first : x.regs R.val = d-48 := congrArg (·-48) read
  refine Verdict.prepend start ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ ?_ ?_
  · unfold typeLevel
    split
    · rfl
    split
    · dsimp only; split <;> rfl
    · rfl
  cases ds with
  | nil =>
    have ok := digits d (.head _)
    simp [digit] at ok
    have eq : typeLevel [d] = some (.sort (d-48+1)) := by
      simp [typeLevel,zero,suffixValue,show d-48 ≤ 30 by omega]
    rw [eq,← first]
    have path : Run (B.type_number.drop 3) x B.level x := .yes (decide_eq_true n) .refl
    exact Verdict.prepend path .refl rfl (level _ _)
  | cons e es =>
    have last : es = [] := List.eq_nil_of_length_eq_zero (by simp at n; omega)
    subst es
    have ok := digits e (by simp)
    simp [digit] at ok
    have eq : typeLevel [d,e] =
        if suffixValue [d,e] ≤ 30 then some (.sort (suffixValue [d,e]+1)) else none := by
      simp [typeLevel,zero]
    rw [eq]
    exact twoDigits a n first (At_cons.mp tail).1 ok.1

end FormLang.Stage2.TermParserGuest.Trie
