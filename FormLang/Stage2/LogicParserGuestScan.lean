import FormLang.Stage2.LogicParserGuestDispatch
import FormLang.Stage2.LogicParserGuestIdentifier
import FormLang.Stage2.LogicParserGuestNumber

/-! A full scan of one unframed slice in the actual input window. On
malformed input the guest either halts immediately with a nonzero status or
leaves a raw tape with an unused token. On strict input there is always a
path back to the physical dispatch at the first unconsumed marker. -/
namespace FormLang.Stage2.LogicParserGuest
open SelfHost SelfHost.Stage1
open LogicSource (Bytes Lex Tokens space initial digit letter)

variable {s : St} {a : Names} {c stop : Nat} {cs ds rest : Bytes} {xs : List Raw}

private inductive Chunk (c : Nat) (cs : Bytes) : List Raw → Bytes → Prop where
  | space : LogicSource.space c = true → Chunk c cs [] cs
  | token {x rest} : LogicSource.space c = false → RawPiece c cs x rest → Chunk c cs [x] rest

private theorem Chunk.lex (chunk : Chunk c cs xs rest) {ys} (tail : RawLex rest ys) :
    RawLex (c :: cs) (xs ++ ys) := by
  cases chunk with
  | space sp => exact .space sp tail
  | token ns part => exact .token ns part tail

private theorem Chunk.tail (chunk : Chunk c cs xs rest) {ts} (strict : Lex (c :: cs) ts) :
    ∃ us, Lex rest us := by
  cases chunk with
  | space sp => cases strict with
    | space _ tail => exact ⟨_,tail⟩
    | token ns => rw [sp] at ns; contradiction
  | token ns part => exact part.suffix_lex ns strict

private theorem lookahead {m p} (data : At m p ((ds ++ rest) ++ [stop])) :
    At m p (ds ++ [nextByte rest stop]) := by
  rw [List.append_assoc,At_append] at data
  rw [At_append,At_cons]
  refine ⟨data.1,?_,At_nil _ _⟩
  cases rest <;> exact (At_cons.mp data.2).1

private theorem ends {p : Nat → Bool} (run : LogicSource.Run p ds rest)
    (endRun : p stop = false) : p (nextByte rest stop) = false := by
  cases rest with
  | nil => exact endRun
  | cons x tail => exact run.stop x tail rfl

private theorem not_arrow (bad : nextByte cs stop ≠ 62) : ∀ ts, ¬ Lex (45 :: cs) ts := by
  intro ts h
  cases h with
  | space sp => contradiction
  | token _ part _ =>
    cases part with
    | name start _ | number start _ _ _ => contradiction
    | arrow => exact bad rfl
    | mark mark => contradiction

/-- The exact character interval allowed *inside* a slice is not assumed
here. Even an invalid non-marker byte must follow the actual rejecting edge. -/
def Slice (cs : Bytes) := ∀ c ∈ cs, c ≠ 0 ∧ c ≠ 10

private theorem scan_step (r : Ready s a) (small : stop ≤ 32) (nz : c ≠ 0) (notLF : c ≠ 10)
    (data : At s.mem (s.regs R.pc) ((c :: cs) ++ [stop]))
    (hi : s.regs R.pc + (cs.length + 1) ≤ 786432) :
    (Failed B.lex s ∧ ∀ ts, ¬Lex (c :: cs) ts) ∨
      ∃ pre rest xs t b, cs = pre ++ rest ∧ Chunk c cs xs rest ∧
        Run B.lex s B.lex t ∧ Moved s t a b (pre.length+1) xs := by
  have read : s.mem (s.regs R.pc) = c := (At_cons.mp data).1
  have le : s.regs R.pc ≤ 786432 := by omega
  obtain ⟨l,choice,path⟩ := dispatch (by omega) read nz notLF
  cases choice with
  | invalid range =>
    refine .inl ⟨⟨_,path,?_,r.status.2⟩,?_⟩
    · change s.mem 524286 ≠ 0; rw [r.status.1]; decide
    · intro _ strict; have := strict.stripped c (.head _); omega
  | space sp =>
    obtain ⟨t,run,move⟩ := whitespace r.fetched
    exact .inr ⟨[],cs,_,t,a,rfl,.space sp,path.trans run,move.fetched⟩
  | mark noName noDigit ne lo high blank =>
    obtain ⟨t,run,move⟩ := punctuation_run r.fetched le read lo high ne
    exact .inr ⟨[],cs,_,t,a,rfl,.token (by simp [space]; omega) (.mark noName noDigit ne lo high),
      path.trans run,move.fetched⟩
  | arrow eq =>
    cases eq
    have more : s.mem (s.regs R.pc+1) = nextByte cs stop := by
      cases cs <;> exact (At_cons.mp (At_cons.mp data).2).1
    by_cases ok : nextByte cs stop = 62
    · obtain ⟨t,run,move⟩ := arrow_run r.fetched le read (more.trans ok)
      cases cs with
      | nil => change stop = 62 at ok; omega
      | cons d ds =>
        change d = 62 at ok; subst d
        exact .inr ⟨[62],ds,_,t,a,rfl,.token rfl .arrow,path.trans run,move.fetched⟩
    · exact .inl ⟨(bad_arrow r.fetched (fun eq => ok (more.symm.trans eq))).before path,not_arrow ok⟩
  | name start =>
    obtain ⟨ds,rest,eq,maximal⟩ : ∃ ds rest, cs = ds ++ rest ∧ LogicSource.Run letter ds rest :=
      ⟨_,_,(List.takeWhile_append_dropWhile ..).symm,raw_run letter cs⟩
    subst cs
    rw [List.length_append] at hi
    rw [← List.cons_append] at data
    obtain ⟨t,b,run,move⟩ := identifier r.fetched read (lookahead data)
      (by change s.regs R.pc + (ds.length+1) ≤ 786432; omega) start maximal.all
      (ends maximal (by simp [letter,initial,digit]; omega))
    have ns : space c = false := by simp [space,initial] at start ⊢; omega
    exact .inr ⟨ds,rest,_,t,b,rfl,.token ns (.name start maximal),path.trans run,move.fetched⟩
  | number start =>
    obtain ⟨ds,rest,eq,maximal⟩ : ∃ ds rest, cs = ds ++ rest ∧ LogicSource.Run digit ds rest :=
      ⟨_,_,(List.takeWhile_append_dropWhile ..).symm,raw_run digit cs⟩
    subst cs
    rw [List.length_append] at hi
    rw [← List.cons_append] at data
    obtain ⟨t,run,move⟩ := numeral r.fetched read (lookahead data)
      (by change s.regs R.pc + (ds.length+1) ≤ 786432; omega) start maximal.all
      (ends maximal (by simp [digit]; omega))
    rw [numeric.boundary _ _ small] at move
    have ns : space c = false := by simp [space,digit] at start ⊢; omega
    exact .inr ⟨ds,rest,_,t,a,rfl,.token ns (.number start maximal),path.trans run,move.fetched⟩

/-- Exactly one slice. The result includes a concrete path, not a premise
that some relation between text and the token tape holds on return. -/
theorem scan {cs : Bytes} {s : St} {a : Names} (r : Ready s a) (small : stop ≤ 32)
    (slice : Slice cs) (data : At s.mem (s.regs R.pc) (cs ++ [stop]))
    (hi : s.regs R.pc + cs.length ≤ 786432) :
    (Failed B.lex s ∧ ∀ ts, ¬Lex cs ts) ∨
      ∃ t b xs, Run B.lex s B.lex t ∧ Moved s t a b cs.length xs ∧ RawLex cs xs := by
  cases cs with
  | nil => exact .inr ⟨s,a,[],.refl,r.stay,.nil⟩
  | cons c cs =>
    obtain ⟨nz,notLF⟩ := slice c (.head _)
    rcases scan_step r small nz notLF data hi with bad | ⟨pre,rest,xs,t,b,rfl,chunk,path,move⟩
    · exact .inl bad
    rw [List.length_cons,List.length_append] at hi
    have restSlice : Slice rest := fun d hit => slice d (.tail _ (List.mem_append_right _ hit))
    have next : At t.mem (t.regs R.pc) (rest ++ [stop]) := by
      rw [← List.cons_append,List.append_assoc,At_append,List.length_cons] at data
      rw [move.pc]
      exact move.input r data.2 (by have := r.pc; omega) (by simp; omega)
    have bound : t.regs R.pc + rest.length ≤ 786432 := by rw [move.pc]; omega
    rcases scan move.ready small restSlice next bound with ⟨failed,no⟩ | ⟨u,d,ys,last,moved,raw⟩
    · refine .inl ⟨failed.before path,?_⟩
      intro ts strict; obtain ⟨_,tail⟩ := chunk.tail strict; exact no _ tail
    · refine .inr ⟨u,d,xs ++ ys,path.trans last,?_,chunk.lex raw⟩
      rw [List.length_cons,List.length_append,show pre.length + rest.length + 1 =
        pre.length + 1 + rest.length by omega]
      exact move.trans moved (by have := r.tok; omega)
termination_by cs.length
decreasing_by
  subst_vars
  simp only [List.length_cons,List.length_append]
  omega

end FormLang.Stage2.LogicParserGuest
