import FormLang.Stage2.HostedFilePhases

/-!
# Checked powers and division stack, `files.form` lines 104 to 126

Match a push with the pop that consumes it. The recursive path ends at
`bit` with exactly the caller's stack pointer. Its frame below that point
therefore supplies the actual RAM word for the next subtraction. The length
bound also controls *intermediate* count additions, before quotient recovery.
-/
namespace FormLang.Stage2.HostedFile.Measure
open HostPort
open HostPacking (Registers powers divide)

def Fixed (i : Fin 21) : Prop := i.val ≤ 5 ∨ 12 ≤ i.val

def values (s : St) : Registers := ⟨s.regs R.left, s.regs R.count, s.regs R.last⟩

private def next (q : Nat) (r : Registers) : Registers :=
  let twice := r.count + r.count
  let c := if r.left < q then twice else twice + 1
  ⟨if r.left < q then r.left else r.left - q, c, if q = 8 then c else r.last⟩

private theorem next_eq (size q : Nat) (more : 0 < q ∧ q ≤ size) :
    divide size q = next q (divide size (q+q)) := by
  unfold divide
  rw [powers,ite_eq_left more,List.foldr_cons]
  rfl

private theorem next_bound (q n : Nat) (r : Registers) (lt : r.count < 2^n) :
    (next q r).count < 2^(n+1) := by
  rw [Nat.pow_succ]
  simp only [next]
  split <;> omega

private def pushed (s : St) : St :=
  let t := store s (s.regs R.p) (s.regs R.q)
  setReg (setReg t R.p (s.regs R.p + 1)) R.q (s.regs R.q + s.regs R.q)

private theorem push_run (s : St) (lo : 50020 ≤ s.regs R.p) (hi : s.regs R.p < 50044)
    (cap : s.regs R.size ≤ 8388608) (more : s.regs R.q ≤ s.regs R.size) :
    Run B.powers s B.powers (pushed s) [] := by
  have off : s.regs R.p ≠ 9999 := by omega
  have addr : s.regs R.p < 33554432 := by omega
  have ptr : s.regs R.p + 1 < 2^64 := by omega
  have dbl : s.regs R.q + s.regs R.q < 2^64 := by omega
  refine .no (decide_eq_false (Nat.not_lt.mpr more)) ?_
  refine .store' off ⟨trivial,trivial,addr⟩ ?_
  exact .assign' ⟨trivial,trivial,ptr⟩ (.assign' ⟨trivial,trivial,dbl⟩ (.jump .refl))

private def twice (s : St) : St :=
  setReg (setReg s R.p (s.regs R.p - 1)) R.count (s.regs R.count + s.regs R.count)

private def shifted (s : St) (q : Nat) : St :=
  let t := twice s
  if s.regs R.left < q then t
  else setReg (setReg t R.left (s.regs R.left - q)) R.count (t.regs R.count + 1)

private def popped (s : St) (q : Nat) : St :=
  let t := shifted s q
  if q = 8 then setReg t R.last (t.regs R.count) else t

private theorem save_run (s : St) (q : Nat) (addr : s.regs R.p < 33554432)
    (word : s.mem (s.regs R.p) = q) :
    Run B.shifted s B.bit (if q = 8 then setReg s R.last (s.regs R.count) else s) [] := by
  subst q
  split
  · rename_i eq
    exact .no' (decide_eq_false (fun ne => ne eq)) ⟨⟨trivial,addr⟩,trivial⟩ (.assign (.jump .refl))
  · rename_i ne
    exact .yes' (decide_eq_true ne) ⟨⟨trivial,addr⟩,trivial⟩ .refl

private theorem pop_run (s : St) (q : Nat) (lo : 50020 < s.regs R.p) (hi : s.regs R.p ≤ 50044)
    (word : s.mem (s.regs R.p - 1) = q) (small : s.regs R.count < 2^24) :
    Run B.bit s B.bit (popped s q) [] := by
  have addr : s.regs R.p - 1 < 33554432 := by omega
  have dbl : s.regs R.count + s.regs R.count < 2^64 := by omega
  have inc : s.regs R.count + s.regs R.count + 1 < 2^64 := by omega
  refine .no (decide_eq_false (Nat.ne_of_gt lo)) ?_
  have path : Run B.pop s B.shifted (shifted s q) [] := by
    refine .assign (.assign' ⟨trivial,trivial,dbl⟩ ?_)
    subst q
    simp only [shifted]
    split
    · rename_i lt
      exact .yes' (decide_eq_true lt) ⟨trivial,trivial,addr⟩ .refl
    · rename_i ge
      refine .no' (decide_eq_false ge) ⟨trivial,trivial,addr⟩ ?_
      exact .assign' ⟨trivial,trivial,addr⟩ (.assign' ⟨trivial,trivial,inc⟩ (.label .refl))
  have ptr : (shifted s q).regs R.p = s.regs R.p - 1 := by simp only [shifted]; split <;> rfl
  have mem : (shifted s q).mem = s.mem := by simp only [shifted]; split <;> rfl
  exact path.thenSilent (save_run _ _ (ptr.symm ▸ addr) (by rw [ptr,mem,word]))

private theorem popped_spec (s : St) (q : Nat) :
    (popped s q).regs R.p = s.regs R.p - 1 ∧ (popped s q).mem = s.mem ∧
    values (popped s q) = next q (values s) := by
  by_cases left : s.regs R.left < q <;>
    simp only [popped,shifted,next,values,left,ite_true,ite_false] <;>
    split <;> exact ⟨rfl,rfl,rfl⟩

private theorem fixed_ne {i : Fin 21} (h : Fixed i) {j : Fin 21}
    (lo : 6 ≤ j.val) (hi : j.val < 12) : i ≠ j := by
  unfold Fixed at h
  intro eq; subst i; omega

private theorem popped_regs (s : St) (q : Nat) {i : Fin 21} (fix : Fixed i) :
    (popped s q).regs i = s.regs i := by
  have p : i ≠ R.p := fixed_ne fix (by decide) (by decide)
  have c : i ≠ R.count := fixed_ne fix (by decide) (by decide)
  have l : i ≠ R.left := fixed_ne fix (by decide) (by decide)
  have z : i ≠ R.last := fixed_ne fix (by decide) (by decide)
  simp only [popped,shifted]
  split <;> split <;> simp only [twice,setReg,p,c,l,z,ite_false]

private structure Loop (s t : St) (n : Nat) : Prop where
  run : Run B.powers s B.bit t []
  ptr : t.regs R.p = s.regs R.p
  result : values t = divide (s.regs R.size) (s.regs R.q)
  small : t.regs R.count < 2^n
  regs : ∀ i, Fixed i → t.regs i = s.regs i
  mem : ∀ i, i < s.regs R.p ∨ 50044 ≤ i → t.mem i = s.mem i

private theorem stop (s : St) (n : Nat) (done : s.regs R.size < s.regs R.q) : ∃ t, Loop s t n := by
  let t := setReg (setReg (setReg s R.left (s.regs R.size)) R.count 0) R.last 0
  refine ⟨t,.yes (decide_eq_true done) (.assign (.assign (.assign (.label .refl)))),rfl,?_,
    Nat.pow_pos (by decide : 0 < 2),?_,fun _ _ => rfl⟩
  · unfold divide
    rw [powers,ite_eq_right (by omega),List.foldr_nil]
    rfl
  intro i fix
  have c : i ≠ R.count := fixed_ne fix (by decide) (by decide)
  have l : i ≠ R.left := fixed_ne fix (by decide) (by decide)
  have z : i ≠ R.last := fixed_ne fix (by decide) (by decide)
  simp only [t,setReg,c,l,z,ite_false]

private theorem extend (s u : St) (n : Nat) (lo : 50020 ≤ s.regs R.p)
    (room : s.regs R.p + (n+1) ≤ 50044) (cap : s.regs R.size ≤ 8388608)
    (more : 0 < s.regs R.q ∧ s.regs R.q ≤ s.regs R.size) (sub : Loop (pushed s) u n) :
    Loop s (popped u (s.regs R.q)) (n+1) := by
  have ptr : u.regs R.p = s.regs R.p + 1 := sub.ptr
  have word : u.mem (u.regs R.p - 1) = s.regs R.q := by
    rw [ptr,Nat.add_sub_cancel,sub.mem _ (.inl (show s.regs R.p < s.regs R.p + 1 from Nat.lt_succ_self _))]
    exact ite_eq_left rfl
  have count := Nat.lt_of_lt_of_le sub.small (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n ≤ 24 by omega))
  have head := push_run s lo (by omega) cap more.2
  have pop := pop_run u (s.regs R.q) (by omega) (by omega) word count
  obtain ⟨pos,mem,vals⟩ := popped_spec u (s.regs R.q)
  refine ⟨(head.thenSilent sub.run).thenSilent pop,by omega,?_,?_,?_,?_⟩
  · rw [vals,sub.result,next_eq _ _ more]; rfl
  · change (values _).count < _
    rw [vals]
    exact next_bound _ _ _ sub.small
  · intro i fix
    have p : i ≠ R.p := fixed_ne fix (by decide) (by decide)
    have q : i ≠ R.q := fixed_ne fix (by decide) (by decide)
    rw [popped_regs _ _ fix,sub.regs _ fix]
    simp only [pushed,store,setReg,p,q,ite_false]
  intro i off
  have nextOff : i < (pushed s).regs R.p ∨ 50044 ≤ i := by
    change i < s.regs R.p + 1 ∨ _; omega
  rw [mem,sub.mem _ nextOff]
  exact ite_eq_right (show i ≠ s.regs R.p by omega)

private theorem loop (n : Nat) (s : St) (lo : 50020 ≤ s.regs R.p)
    (room : s.regs R.p + n ≤ 50044) (cap : s.regs R.size ≤ 8388608)
    (pos : 0 < s.regs R.q) (depth : (powers (s.regs R.size) (s.regs R.q)).length ≤ n) :
    ∃ t, Loop s t n := by
  induction n generalizing s with
  | zero =>
    apply stop
    rw [powers] at depth
    split at depth
    · simp at depth
    · omega
  | succ n ih =>
    by_cases done : s.regs R.size < s.regs R.q
    · exact stop _ _ done
    have more := And.intro pos (Nat.le_of_not_lt done)
    rw [powers,ite_eq_left more,List.length_cons,Nat.succ_le_succ_iff] at depth
    have ptr : (pushed s).regs R.p = s.regs R.p + 1 := rfl
    have dbl : (pushed s).regs R.q = s.regs R.q + s.regs R.q := rfl
    obtain ⟨u,sub⟩ := ih (pushed s) (by omega) (by omega) cap (by omega) depth
    exact ⟨_,extend s u n lo room cap more sub⟩

structure Division (s t : St) : Prop where
  regs : ∀ i, Fixed i → t.regs i = s.regs i
  mem : ∀ i, i < 50020 ∨ 50044 ≤ i → t.mem i = s.mem i
  result : values t = divide (s.regs R.size) (s.regs R.width)
  small : t.regs R.count < 2^24

theorem stack (s : St) (cap : s.regs R.size ≤ 8388608) (width : HostPacking.Width (s.regs R.width)) :
    ∃ t, Run B.stack s B.measured t [] ∧ Division s t := by
  let u := setReg (setReg s R.p 50020) R.q (s.regs R.width)
  have start : Run B.stack s B.powers u [] := .assign (.assign (.label .refl))
  obtain ⟨t,done⟩ := loop 24 u (Nat.le_refl 50020) (Nat.le_refl 50044) cap width.pos
    (HostPacking.powers_bound cap width)
  have close : Run B.bit t B.measured t [] := .yes (decide_eq_true done.ptr) .refl
  refine ⟨_,(start.thenSilent done.run).thenSilent close,?_,done.mem,done.result,done.small⟩
  intro i fix
  have p : i ≠ R.p := fixed_ne fix (by decide) (by decide)
  have q : i ≠ R.q := fixed_ne fix (by decide) (by decide)
  rw [done.regs _ fix]
  simp only [u,setReg,p,q,ite_false]

end FormLang.Stage2.HostedFile.Measure
