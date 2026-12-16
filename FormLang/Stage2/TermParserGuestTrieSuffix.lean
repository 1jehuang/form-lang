import FormLang.Stage2.TermParserGuestTrieNumber

/-! The unbounded `digit` scan and exact four-byte `Type` prefix check.
A non-digit anywhere in the suffix makes the whole word an identifier,
even after a leading zero, or after three or more digits. -/
namespace FormLang.Stage2.TermParserGuest.Trie
open SelfHost SelfHost.Stage1
open TermSource (Bytes digit ascii keyword classify reservedType)

variable {s t : St} {a : Table} {w ds : Bytes} {d : Nat}

private structure Inspected (s t : St) : Prop extends Quiet s t where
  tag : t.regs R.tag = s.regs R.tag
  val : t.regs R.val = s.regs R.val
  start : t.regs R.start = s.regs R.start
  n : t.regs R.n = s.regs R.n

private theorem Inspected.refl : Inspected s s := ⟨.refl,rfl,rfl,rfl,rfl⟩

private theorem Inspected.slot {v} (done : Inspected (setReg s R.slot v) t) : Inspected s t :=
  ⟨⟨⟨done.saved.tok,done.saved.globals,done.saved.spaced,done.saved.budget⟩,
    done.mem,done.heap,done.pc⟩,done.tag,done.val,done.start,done.n⟩

private theorem digits (data : At s.mem (s.regs R.slot) (d :: ds))
    (stop : s.regs R.pc = s.regs R.slot + (ds.length+1)) :
    ∃ t, Run B.digit s (if (d :: ds).all digit then B.type_number else B.emit_token) t ∧
      Inspected s t := by
  induction ds generalizing d s
  all_goals
    obtain ⟨read,rest⟩ := At_cons.mp data
    by_cases low : s.mem (s.regs R.slot) < 48
    · have neg : digit d = false := by simp [digit]; omega
      rw [List.all_cons,neg,Bool.false_and]; exact ⟨s,.yes (decide_eq_true low) .refl,.refl⟩
    by_cases high : s.mem (s.regs R.slot) > 57
    · have neg : digit d = false := by simp [digit]; omega
      rw [List.all_cons,neg,Bool.false_and]
      exact ⟨s,.no (decide_eq_false low) (.yes (decide_eq_true high) .refl),.refl⟩
    have pos : digit d = true := by simp [digit]; omega
    rw [List.all_cons,pos,Bool.true_and]
    let x := setReg s R.slot (s.regs R.slot + 1)
    have step : Run B.digit s (B.digit.drop 3) x :=
      .no (decide_eq_false low) (.no (decide_eq_false high) (.assign .refl))
  · have endScan : ¬ s.regs R.slot + 1 < s.regs R.pc := by simp at stop; omega
    exact ⟨x,step.trans (.no (decide_eq_false endScan) .refl),Inspected.slot .refl⟩
  · rename_i e es ih
    rw [List.length_cons] at stop
    have more : s.regs R.slot + 1 < s.regs R.pc := by omega
    have next : x.regs R.pc = x.regs R.slot + (es.length+1) := by
      change s.regs R.pc = s.regs R.slot + 1 + _; omega
    obtain ⟨u,path,done⟩ := ih (s := x) rest next
    exact ⟨u,step.trans (.yes (decide_eq_true more) path),Inspected.slot done⟩

private def Header (s : St) : Prop := s.mem (s.regs R.start) = 84 ∧
  s.mem (s.regs R.start+1) = 121 ∧ s.mem (s.regs R.start+2) = 112 ∧ s.mem (s.regs R.start+3) = 101

private theorem header_iff (data : At s.mem (s.regs R.start) w) (long : 5 ≤ w.length) :
    Header s ↔ w.take 4 = ascii "Type" := by
  match w with
  | [] | [_] | [_,_] | [_,_,_] => contradiction
  | a::b::c::e::rest =>
    simp only [At_cons] at data
    obtain ⟨x,y,z,v,_⟩ := data
    simp [Header,x,y,z,v,show ascii "Type" = [84,121,112,101] by rfl]

private theorem header (enough : ¬s.regs R.n < 5) :
    (Run B.type_suffix s B.emit_token s ∧ ¬Header s) ∨
    (Run B.type_suffix s B.digit (setReg s R.slot (s.regs R.start+4)) ∧ Header s) := by
  have start : Run B.type_suffix s (B.type_suffix.drop 1) s := .no (decide_eq_false enough) .refl
  by_cases x : s.mem (s.regs R.start) ≠ 84
  · exact .inl ⟨start.trans (.yes (decide_eq_true x) .refl),fun h => x h.1⟩
  have first : Run B.type_suffix s (B.type_suffix.drop 2) s := start.trans (.no (decide_eq_false x) .refl)
  by_cases y : s.mem (s.regs R.start+1) ≠ 121
  · exact .inl ⟨first.trans (.yes (decide_eq_true y) .refl),fun h => y h.2.1⟩
  have second : Run B.type_suffix s (B.type_suffix.drop 3) s := first.trans (.no (decide_eq_false y) .refl)
  by_cases z : s.mem (s.regs R.start+2) ≠ 112
  · exact .inl ⟨second.trans (.yes (decide_eq_true z) .refl),fun h => z h.2.2.1⟩
  have third : Run B.type_suffix s (B.type_suffix.drop 4) s := second.trans (.no (decide_eq_false z) .refl)
  by_cases v : s.mem (s.regs R.start+3) ≠ 101
  · exact .inl ⟨third.trans (.yes (decide_eq_true v) .refl),fun h => v h.2.2.2⟩
  exact .inr ⟨third.trans (.no (decide_eq_false v) (.assign (.label .refl))),
    Decidable.not_not.mp x,Decidable.not_not.mp y,Decidable.not_not.mp z,Decidable.not_not.mp v⟩

private theorem plain (valid : a.valid w) (val : s.regs R.val = a.addr w)
    (tag : s.regs R.tag = 1) (key : keyword w = none) (other : reservedType w = false)
    (path : Run B.type_suffix s B.emit_token t) (keep : Inspected s t) :
    Verdict B.type_suffix s a (classify w) := by
  rw [TermSource.classify_ident_iff.mpr ⟨other,key,rfl⟩]
  exact ⟨t,path,keep.toQuiet,keep.tag.trans tag,⟨valid,keep.val.trans val⟩,keep.val⟩

/-- The fallback after all eight immediate keyword checks. -/
theorem type_suffix (valid : a.valid w) (val : s.regs R.val = a.addr w) (tag : s.regs R.tag = 1)
    (n : s.regs R.n = w.length) (pc : s.regs R.pc = s.regs R.start + w.length)
    (data : At s.mem (s.regs R.start) w) (key : keyword w = none) (notType : w ≠ ascii "Type") :
    Verdict B.type_suffix s a (classify w) := by
  by_cases short : s.regs R.n < 5
  · refine plain valid val tag key ?_ (.yes (decide_eq_true short) .refl) .refl
    simp [reservedType,List.take_of_length_le (show w.length ≤ 4 by omega),notType]
  have len : 5 ≤ w.length := by omega
  rcases header short with ⟨path,no⟩ | ⟨path,yes⟩
  · have ne := mt (header_iff data len).mpr no
    exact plain valid val tag key (by simp [reservedType,ne]) path .refl
  have pre := (header_iff data len).mp yes
  have full : w = ascii "Type" ++ w.drop 4 := by rw [← pre,List.take_append_drop]
  generalize w.drop 4 = suffix at full
  cases suffix with
  | nil => simp at full; contradiction
  | cons d ds =>
    subst w
    have count : (ascii "Type" ++ d :: ds).length = ds.length + 5 := by
      rw [List.length_append,show (ascii "Type").length = 4 by rfl,List.length_cons]; omega
    rw [count] at n pc
    let x := setReg s R.slot (s.regs R.start+4)
    have tail : At s.mem (s.regs R.start+4) (d :: ds) := (At_append.mp data).2
    have stop : x.regs R.pc = x.regs R.slot + (ds.length+1) := by
      change s.regs R.pc = s.regs R.start + 4 + _; omega
    obtain ⟨t,run,done⟩ := digits (s := x) tail stop
    have keep : Inspected s t := Inspected.slot done
    cases ok : (d :: ds).all digit with
    | false =>
      rw [ok] at run
      refine plain valid val tag key ?_ (path.trans run) keep
      simp [reservedType,show ascii "Type" = [84,121,112,101] by rfl,ok]
    | true =>
      rw [ite_eq_left ok] at run
      have all := List.all_eq_true.mp ok
      rw [TermSource.classify_type _ all]
      refine Verdict.prepend (path.trans run) keep.toQuiet (by rw [keep.val])
        (type_number a ?_ (keep.n.trans n) all)
      rw [keep.mem,keep.start]; exact tail

end FormLang.Stage2.TermParserGuest.Trie
