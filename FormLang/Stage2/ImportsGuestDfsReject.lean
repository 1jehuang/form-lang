import FormLang.Stage2.ImportsGuestDfsExit

/-! Malformed imports are reported at the first illegal byte, not at the
start of the file. When only a suffix is invalid the machine really does
intern the valid prefix, potentially allocating nodes before rejection. -/
namespace FormLang.Stage2.ImportsGuest.Dfs
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie
open ProofSource (identChar)

variable {s : St} {c : Nat} {files : List File} {d : Dict} {st : State} {stack : Stack}
  {name key src body : Cells}

private theorem badTail {xs : Cells} (bad : xs.all identChar = false) :
    ∃ pre b post, xs = pre ++ b :: post ∧ pre.all identChar = true ∧ identChar b = false := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases h : identChar a with
    | false => exact ⟨[],a,xs,rfl,rfl,h⟩
    | true =>
      rw [List.all_cons,h,Bool.true_and] at bad
      obtain ⟨pre,b,post,rfl,ok,no⟩ := ih bad
      exact ⟨a :: pre,b,post,rfl,by rw [List.all_cons,h,ok]; rfl,no⟩

private theorem badLetter (mode : s.regs R.mode = 2) (read : s.mem (s.regs R.p) = c)
    (range : s.regs R.p < s.regs R.stop) (limit : s.regs R.stop < s.regs R.limit)
    (byte : 1 ≤ c ∧ c ≤ 255)
    (illegal : ¬(c = 95 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 65 ≤ c ∧ c ≤ 90 ∨
      s.regs R.p ≠ s.regs R.start ∧ 48 ≤ c ∧ c ≤ 57))
    (zero : s.mem 524287 = 0) : Exit B.letter s .badImport := by
  subst c
  let b := s.mem (s.regs R.p)
  let t := setReg s R.ch b
  have bad : Run B.bad_name t B.bad_import t :=
    Run.no (decide_eq_false (fun ne => ne mode)) (Run.label Run.refl)
  apply (badImport (s := t) zero).pre
  refine Run.no (decide_eq_false (Nat.not_le_of_gt (Nat.lt_trans range limit)))
    (Run.no (decide_eq_false (Nat.ne_of_lt range)) (Run.assign ?_))
  refine Run.no (decide_eq_false (show b ≠ 0 by omega))
    (Run.no (decide_eq_false (Nat.not_lt_of_ge byte.2)) ?_)
  refine Run.no (decide_eq_false (show s.regs R.mode ≠ 0 by omega))
    (Run.no (decide_eq_false (show b ≠ 95 by omega)) ?_)
  by_cases high : b > 122
  · exact Run.yes (l := .bad_name) (decide_eq_true high) bad
  refine Run.no (decide_eq_false high) (Run.no (decide_eq_false (show ¬b ≥ 97 by omega)) ?_)
  by_cases gap : b > 90
  · exact Run.yes (l := .bad_name) (decide_eq_true gap) bad
  refine Run.no (decide_eq_false gap) (Run.no (decide_eq_false (show ¬b ≥ 65 by omega)) ?_)
  by_cases atStart : s.regs R.p = s.regs R.start
  · exact Run.yes (l := .bad_name) (decide_eq_true atStart) bad
  refine Run.no (decide_eq_false atStart) ?_
  by_cases notDigit : b > 57
  · exact Run.yes (l := .bad_name) (decide_eq_true notDigit) bad
  exact Run.no (decide_eq_false notDigit)
    (Run.yes (l := .bad_name) (decide_eq_true (show b < 48 by omega)) bad)

theorem badName (inv : Inv d (s.regs R.heap) s.mem) (mode : s.regs R.mode = 2)
    (start : s.regs R.p = s.regs R.start) (lo : 2700000 ≤ s.regs R.p)
    (stop : s.regs R.stop = s.regs R.p + key.length) (hi : s.regs R.stop < 4797152)
    (limit : s.regs R.limit = 4797152) (input : At s.mem (s.regs R.p) key)
    (bytes : Bytes key) (ne : key ≠ []) (invalid : identifier key = false)
    (zero : s.mem 524287 = 0) : Exit B.intern s .badImport := by
  cases key with
  | nil => contradiction
  | cons c cs =>
    by_cases first : c = 95 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122
    · have tail : cs.all identChar = false := by simpa [identifier,first] using invalid
      obtain ⟨pre,b,post,rfl,ok,bad⟩ := badTail tail
      rw [←List.cons_append] at input bytes stop
      obtain ⟨data,rest⟩ := At_append.mp input
      obtain ⟨valid,next⟩ := List.forall_mem_append.mp bytes
      rw [List.length_append,List.length_cons (a := b)] at stop
      obtain ⟨e,t,path,a,_⟩ := Trie.intern inv start.symm lo limit (by omega) (by omega) data valid
        (by simp) (.inr (by simp [identifier,first,ok]))
      have read : t.mem (t.regs R.p) = b := by
        rw [a.p,a.same _ (by omega) (by omega)]
        exact (At_cons.mp rest).1
      have below : t.regs R.p < t.regs R.stop := by rw [a.p,a.stop]; omega
      have cap : t.regs R.stop < t.regs R.limit := by rw [a.stop,a.limit]; omega
      apply Exit.pre _ path
      apply badLetter (a.mode.trans mode) read below cap (next _ (.head _)) _
        ((a.same _ (by decide) (by decide)).trans zero)
      simp only [identChar,decide_eq_false_iff_not] at bad; omega
    · let t := setReg s R.link 5000
      have path : Run B.intern s B.letter t := Run.assign (Run.label Run.refl)
      rw [List.length_cons] at stop
      apply Exit.pre _ path
      exact badLetter mode (At_cons.mp input).1
        (show s.regs R.p < s.regs R.stop by omega) (show s.regs R.stop < s.regs R.limit by omega)
        (bytes _ (.head _)) (by change ¬(_ ∨ _ ∨ _ ∨ s.regs R.p ≠ s.regs R.start ∧ _); omega) zero

theorem Scan.malformed (a : Scan files name stack st src d s) (parsed : parse src = ⟨[],body,true⟩) :
    Exit B.next_line s .badImport := by
  rcases Line.malformed a.input parsed (a.bodyRoom parsed) with
    ⟨t,run,count,_⟩ | ⟨t,key,rest,run,r,ne,bad,bytes⟩
  · exact (badImport (count.trans a.unpublished)).pre run
  · have active := (a.savedSuffix r).1
    have := r.p; have := r.start; have := a.text.lower
    have := a.text.upper; have := r.resume; have := r.gap
    exact (badName active.db.trie active.mode r.p (by omega) (by rw [r.p,r.stop])
      (by omega) active.limit (by rw [r.p]; exact r.span) bytes ne bad active.unpublished).pre run

end FormLang.Stage2.ImportsGuest.Dfs
