import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestContract

/-! The shared `keyword` loop of module.form. The comparison key is exact
through nine characters. A longer token leaves `p` at its tenth character
and takes `long_word`, not an arithmetic wraparound. The extra `term(`
stop is only enabled for a keyword not at the beginning of its line. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

namespace Word

variable {s t : St} {w xs ys : Cells} {c : Nat}

def Valid (w : Cells) := ∀ c ∈ w, 32 < c ∧ c ≤ 127

def radix (w : Cells) := w.foldl (fun n c => 128 * n + c) 0

def key (w : Cells) := if w.length ≤ 9 then radix w else 0

private theorem snoc {P : Cells → Prop} (nil : P [])
    (step : ∀ w c, P w → P (w ++ [c])) (w : Cells) : P w := by
  rw [← List.reverse_reverse w]
  generalize w.reverse = v
  induction v with
  | nil => exact nil
  | cons c v ih => rw [List.reverse_cons]; exact step _ _ ih

private theorem radix_snoc (w : Cells) (c : Nat) : radix (w ++ [c]) = 128 * radix w + c := by
  simp [radix]

private theorem radix_inj (a : Valid xs) (b : Valid ys) (eq : radix xs = radix ys) :
    xs = ys := by
  induction xs using snoc generalizing ys with
  | nil =>
    induction ys using snoc with
    | nil => rfl
    | step ys d _ =>
      have := b d (by simp)
      rw [radix_snoc,show radix [] = 0 by rfl] at eq; omega
  | step xs c ih =>
    have := a c (by simp)
    rw [radix_snoc] at eq
    induction ys using snoc with
    | nil => rw [show radix [] = 0 by rfl] at eq; omega
    | step ys d _ =>
      have := b d (by simp)
      rw [radix_snoc] at eq
      rw [ih (fun i h => a i (List.mem_append_left _ h))
        (fun i h => b i (List.mem_append_left _ h)) (by omega),show c = d by omega]

theorem compare (ok : Valid xs) (w : Cells) (n : Nat) (good : Valid w)
    (len : w.length ≤ 9) (val : radix w = n) (nz : n ≠ 0) : key xs = n ↔ xs = w := by
  unfold key
  split
  · rw [← val]; exact ⟨radix_inj ok good,congrArg radix⟩
  · exact iff_of_false (Ne.symm nz) (by intro eq; subst xs; contradiction)

theorem token_valid (ok : ∀ c ∈ xs, c ≤ 127) : Valid (token xs) := by
  intro c hc
  have good : (!space c) = true := List.all_eq_true.mp List.all_takeWhile c hc
  have mem : c ∈ token xs ++ xs.dropWhile (!space ·) := List.mem_append_left _ hc
  exact ⟨by simpa [space] using good,ok c (by simpa [token] using mem)⟩

private theorem step_test (live : s.regs R.p ≠ s.regs R.stop) (read : s.mem (s.regs R.p) = c)
    (big : 32 < c) (guard : s.regs R.start ≠ s.regs R.line → c = 40 → s.regs R.key ≠ 244939117) :
    Run B.letter s B.accumulate (setReg s R.ch c) := by
  subst c
  refine .no (decide_eq_false live) (.assign (.no (decide_eq_false (Nat.not_le.mpr big)) ?_))
  by_cases par : s.mem (s.regs R.p) = 40
  · refine .no (decide_eq_false (not_not_intro par)) ?_
    by_cases first : s.regs R.start = s.regs R.line
    · exact .yes (decide_eq_true first) .refl
    · exact .no (decide_eq_false first) (.no (decide_eq_false (guard first par)) (.label .refl))
  · exact .yes (decide_eq_true par) .refl

private def double (s : St) := setReg s R.key (s.regs R.key + s.regs R.key)

private def shifted (s : St) := double (double (double (double (double (double s)))))

private def advance (s : St) :=
  let u := shifted s
  setReg (setReg u R.key (u.regs R.key + u.regs R.key + s.regs R.ch)) R.p (s.regs R.p + 1)

private theorem advance_run (short : s.regs R.p < s.regs R.start + 9) :
    Run B.accumulate s B.letter (advance s) :=
  .no (decide_eq_false (Nat.not_le.mpr short))
    (.assign (.assign (.assign (.assign (.assign (.assign (.assign (.assign (.jump .refl)))))))))

private theorem advance_key (s : St) :
    (advance s).regs R.key = 128 * s.regs R.key + s.regs R.ch := by
  have dbl (u : St) : (double u).regs R.key = 2 * u.regs R.key := by rw [Nat.two_mul]; rfl
  change (shifted s).regs R.key + (shifted s).regs R.key + s.regs R.ch = _
  simp only [shifted,dbl]; omega

private theorem advance_regs (s : St) (i : Fin 23) (hp : i ≠ R.p) (hk : i ≠ R.key) :
    (advance s).regs i = s.regs i := by
  simp only [advance,shifted,double,setReg,ite_eq_right hp,ite_eq_right hk]

/-- Full word accounting at the dispatch instruction, including the case
where the tenth byte is never added to the key. -/
structure Result (w : Cells) (s t : St) : Prop where
  run : Run B.keyword s B.dispatch t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → i ≠ R.start → i ≠ R.key → t.regs i = s.regs i
  start : t.regs R.start = s.regs R.p
  p : t.regs R.p = s.regs R.p + min w.length 9
  key : t.regs R.key = Word.key w

private structure Loop (w : Cells) (s t : St) : Prop where
  run : Run B.letter s B.dispatch t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → i ≠ R.key → t.regs i = s.regs i
  p : t.regs R.p = s.regs R.start + min w.length 9
  key : t.regs R.key = Word.key w

private theorem leave {rest : Cells} (data : At s.mem (s.regs R.p) rest)
    (stop : s.regs R.p + rest.length = s.regs R.stop)
    (close : rest.headD 32 ≤ 32 ∨ (rest.headD 32 = 40 ∧ s.regs R.start ≠ s.regs R.line ∧
      s.regs R.key = 244939117)) : ∃ t, Run B.letter s B.dispatch t ∧ t.mem = s.mem ∧
      ∀ i, i ≠ R.ch → t.regs i = s.regs i := by
  cases rest with
  | nil => exact ⟨s,.yes (decide_eq_true stop) .refl,rfl,fun _ _ => rfl⟩
  | cons c cs =>
    have ne : s.regs R.p ≠ s.regs R.stop := by rw [List.length_cons] at stop; omega
    obtain ⟨hd,_⟩ := At_cons.mp data
    refine ⟨setReg s R.ch (s.mem (s.regs R.p)),.no (decide_eq_false ne) (.assign ?_),rfl,
      fun i hi => ite_eq_right hi⟩
    change c ≤ 32 ∨ (c = 40 ∧ _) at close
    rcases close with h|⟨rfl,diff,hit⟩
    · exact .yes (decide_eq_true (hd ▸ h : s.mem (s.regs R.p) ≤ 32)) .refl
    · exact .no (decide_eq_false (show ¬ s.mem (s.regs R.p) ≤ 32 by omega))
        (.no (decide_eq_false (not_not_intro hd))
          (.no (decide_eq_false diff) (.yes (decide_eq_true hit) .refl)))

private theorem loop {pre rest : Cells} (pos : s.regs R.p = s.regs R.start + pre.length)
    (short : pre.length ≤ 9) (value : s.regs R.key = radix pre)
    (data : At s.mem (s.regs R.p) (w ++ rest))
    (stop : s.regs R.p + (w ++ rest).length = s.regs R.stop) (ok : Valid (pre ++ w))
    (guard : s.regs R.start ≠ s.regs R.line → ∀ tail, pre ++ w ≠ ascii "term" ++ 40 :: tail)
    (close : rest.headD 32 ≤ 32 ∨ (rest.headD 32 = 40 ∧ s.regs R.start ≠ s.regs R.line ∧
      pre ++ w = ascii "term")) : ∃ t, Loop (pre ++ w) s t := by
  induction w generalizing pre s with
  | nil =>
    rw [List.append_nil] at close ⊢
    obtain ⟨t,run,mem,regs⟩ := leave data stop (close.imp_right fun h =>
      ⟨h.1,h.2.1,by rw [value,h.2.2]; rfl⟩)
    refine ⟨t,run,mem,fun i _ b _ => regs i b,?_,?_⟩
    · rw [regs _ (by decide),pos,Nat.min_eq_left short]
    · rw [regs _ (by decide),value,key,ite_eq_left short]
  | cons c w ih =>
    rw [List.cons_append] at data stop
    obtain ⟨hd,tl⟩ := At_cons.mp data
    rw [List.length_cons] at stop
    have noterm : s.regs R.start ≠ s.regs R.line → c = 40 → s.regs R.key ≠ 244939117 := by
      intro diff par hit
      have eq := radix_inj (xs := pre) (ys := ascii "term")
        (fun i h => ok i (List.mem_append_left _ h)) (by unfold Valid; decide)
        (value.symm.trans hit)
      exact guard diff w (by rw [eq,par])
    have test := step_test (s := s) (by omega) hd (ok c (by simp)).1 noterm
    by_cases small : pre.length < 9
    · let u := advance (setReg s R.ch c)
      have frame (i : Fin 23) (a : i ≠ R.p) (b : i ≠ R.ch) (d : i ≠ R.key) :
          u.regs i = s.regs i := (advance_regs _ i a d).trans (ite_eq_right b)
      have start := frame R.start (by decide) (by decide) (by decide)
      have line := frame R.line (by decide) (by decide) (by decide)
      have inc : u.regs R.p = s.regs R.p + 1 := rfl
      have val : u.regs R.key = radix (pre ++ [c]) := by
        rw [radix_snoc,← value]; exact advance_key (setReg s R.ch c)
      obtain ⟨t,out⟩ := ih (s := u) (pre := pre ++ [c])
        (by rw [inc,start,List.length_append,List.length_singleton]; omega)
        (by rw [List.length_append,List.length_singleton]; omega) val tl
        (by rw [inc,frame _ (by decide) (by decide) (by decide)]; omega)
        (by simpa using ok) (by simpa [start,line] using guard) (by simpa [start,line] using close)
      rw [List.append_assoc,List.singleton_append] at out
      refine ⟨t,test.trans ((advance_run (by change s.regs R.p < s.regs R.start + 9; omega)).trans
        out.run),out.mem,fun i a b d => (out.regs i a b d).trans (frame i a b d),?_,out.key⟩
      rw [out.p,start]
    · have over : 9 < (pre ++ c :: w).length := by rw [List.length_append,List.length_cons]; omega
      refine ⟨setReg (setReg s R.ch c) R.key 0,test.trans
        (.yes (decide_eq_true (show s.regs R.start + 9 ≤ s.regs R.p by omega))
          (.assign (.label .refl))),rfl,fun i _ b d => by simp [setReg,b,d],?_,?_⟩
      · rw [Nat.min_eq_right (Nat.le_of_lt over),← show pre.length = 9 by omega]; exact pos
      · rw [key,ite_eq_right (Nat.not_le.mpr over)]; rfl

theorem run {rest : Cells} (ok : Valid w) (data : At s.mem (s.regs R.p) (w ++ rest))
    (stop : s.regs R.p + (w ++ rest).length = s.regs R.stop)
    (guard : s.regs R.p ≠ s.regs R.line → ∀ tail, w ≠ ascii "term" ++ 40 :: tail)
    (close : rest.headD 32 ≤ 32 ∨ (rest.headD 32 = 40 ∧ s.regs R.p ≠ s.regs R.line ∧
      w = ascii "term")) : ∃ t, Result w s t := by
  let u := setReg (setReg s R.start (s.regs R.p)) R.key 0
  obtain ⟨t,out⟩ := loop (s := u) (pre := []) rfl (by decide) rfl data stop ok guard close
  refine ⟨t,.assign (.assign (.label out.run)),out.mem,?_,out.regs _ (by decide) (by decide)
    (by decide),out.p,out.key⟩
  exact fun i a b d e => (out.regs i a b e).trans (by simp [u,setReg,d,e])

end Word
end FormLang.Stage2.ModuleGuest.Root
