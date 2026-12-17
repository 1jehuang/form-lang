import FormLang.Stage2.HostedCompileCandidateSpec

/-! Slot 23, lines 420 to 430. The prefix invariant includes the whole
RAM, including words beyond the copied span. The four stores in a row
read from successive intermediate memories before `p` is incremented. -/
namespace FormLang.Stage2.HostedCompile.Candidate
open ProofDriver SelfHost SelfHost.Stage1

private theorem write_last (m : RAM) (a : Nat) (xs : List Nat) (x : Nat) :
    write m a (xs ++ [x]) = Isa.upd (write m a xs) (a + xs.length) x := by
  induction xs generalizing m a with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append,write,write,ih,List.length_cons,show a+1+ys.length = a+(ys.length+1) by omega]

theorem write_step (m src : RAM) (a b i : Nat) :
    write m a (read src b (i+1)) = Isa.upd (write m a (read src b i)) (a+i) (src (b+i)) := by
  rw [read_join,show read src (b+i) 1 = [src (b+i)] from rfl,write_last,read_length]

def counter (s : St) (m : RAM) (i : Nat) := setReg (serve s m) R.p i

theorem advance (s : St) (m : RAM) (i j : Nat) :
    setReg (counter s m i) R.p j = counter s m j := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.p <;> simp [counter,setReg,HostPort.setReg,h]

def isaRAM (s : St) (used : Nat) : RAM :=
  write (Isa.upd s.mem 76 (s.regs R.w)) 2100000 (read s.mem (s.regs R.image) used)

def isaAt (s : St) (i used : Nat) : St := counter s (isaRAM s used) i

variable {s : St} {i j : Nat}

theorem isa_frame (s : St) (i a : Nat) (off : a ≠ 76) (out : a < 2100000 ∨ 2100000 + i ≤ a) :
    isaRAM s i a = s.mem a := by
  rw [isaRAM,write_out (by rwa [read_length]),Isa.upd,ite_eq_right off]

private theorem isaStore {p q : Code} {t : St} {k : Fin (2^64)} {a : NamedScalar.Expr 23 true}
    (source : 9000000 ≤ s.regs R.image ∧ s.regs R.image ≤ 18874368) (small : j < 524291)
    (dst : k.val + i = 2100000 + j) (src : a.eval (isaAt s i j) = s.regs R.image + j)
    (safe : HostPort.SafeExpr a (isaAt s i j)) (tail : Run p (isaAt s i (j+1)) q t []) :
    Run (.scalar (.store (.bin (.lit k) .add (.reg R.p)) (.load a)) :: p) (isaAt s i j) q t [] := by
  have off : k.val + i ≠ 9999 := by omega
  have add : k.val + i < 2^64 := by omega
  have wr : k.val + i < 33554432 := by omega
  have rd : a.eval (isaAt s i j) < 33554432 := by omega
  have step : store (isaAt s i j) (k.val+i) (isaRAM s j (a.eval (isaAt s i j))) =
      isaAt s i (j+1) := by
    rw [dst,src,isa_frame s j _ (by omega) (.inr (by omega))]
    unfold isaAt isaRAM
    rw [write_step]
    rfl
  rw [← step] at tail
  exact Run.store off ⟨trivial,trivial,add⟩ ⟨safe,rd⟩ wr tail

private theorem isaRow (source : 9000000 ≤ s.regs R.image ∧ s.regs R.image ≤ 18874368)
    (bound : s.regs R.w ≤ 524288) (more : i < s.regs R.w) :
    Run B.isa_copy (isaAt s i i) B.isa_copy (isaAt s (i+4) (i+4)) [] := by
  have base : s.regs R.image + i < 2^64 := by omega
  have inc : i + 4 < 2^64 := by omega
  refine Run.no (decide_eq_false (Nat.ne_of_lt more)) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt_of_le (Nat.le_of_lt more))) trivial trivial ?_
  refine isaStore source (by omega) rfl rfl ⟨trivial,trivial,base⟩ ?_
  refine isaStore source (by omega) (show 2100001+i = 2100000+(i+1) by omega) rfl
    ⟨⟨trivial,trivial,base⟩,trivial,show s.regs R.image+i+1 < 2^64 by omega⟩ ?_
  refine isaStore source (by omega) (show 2100002+i = 2100000+(i+2) by omega) rfl
    ⟨⟨trivial,trivial,base⟩,trivial,show s.regs R.image+i+2 < 2^64 by omega⟩ ?_
  refine isaStore source (by omega) (show 2100003+i = 2100000+(i+3) by omega) rfl
    ⟨⟨trivial,trivial,base⟩,trivial,show s.regs R.image+i+3 < 2^64 by omega⟩ ?_
  refine Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .isa_copy) ?_)
  change Run B.isa_copy (setReg (counter s (isaRAM s (i+4)) i) R.p (i+4)) _ _ _
  rw [advance]
  exact Run.refl

private theorem isaPrefix (source : 9000000 ≤ s.regs R.image ∧ s.regs R.image ≤ 18874368)
    (bound : s.regs R.w ≤ 524288) (k : Nat) (more : 4*k < s.regs R.w + 4) :
    Run B.final_image s B.isa_copy (isaAt s (4*k) (4*k)) [] := by
  induction k with
  | zero => exact Run.slot (Run.assign trivial (Run.label Run.refl))
  | succ k ih =>
    rw [Nat.mul_succ]
    exact Run.silentThen (ih (by omega)) (isaRow source bound (by omega))

/-- At equality the first branch goes directly to `choose`, including
for a zero-length compiler result. -/
theorem isa (pre : Input s) :
    Run B.final_image s B.choose (isaAt s (s.regs R.w) (s.regs R.w)) [] := by
  obtain ⟨k,rows⟩ := pre.aligned
  have src := pre.image
  have path := isaPrefix (s := s) (by omega) pre.bound k (by omega)
  rw [← rows] at path
  exact Run.silentThen path (Run.yes (l := .choose) (decide_eq_true rfl) trivial trivial Run.refl)

/-- A misaligned result would store a whole last row *before* taking
`p > w` to `halt`. No end pointer or ELF header is read on this path. -/
theorem unaligned (source : s.regs R.image = 18874368 ∨ s.regs R.image = 9000000)
    (bound : s.regs R.w ≤ 524288) (bad : ¬ 4 ∣ s.regs R.w) :
    ∃ used, s.regs R.w < used ∧ used < s.regs R.w + 4 ∧ 4 ∣ used ∧
      Run B.final_image s B.halt (isaAt s used used) [] := by
  let k := s.regs R.w / 4 + 1
  have lo : s.regs R.w < 4*k := by unfold k; omega
  have hi : 4*k < s.regs R.w + 4 := by unfold k; omega
  refine ⟨4*k,lo,hi,⟨k,rfl⟩,Run.silentThen (isaPrefix (by omega) bound k hi) ?_⟩
  exact Run.no (decide_eq_false (Nat.ne_of_gt lo)) trivial trivial
    (Run.yes (l := .halt) (decide_eq_true lo) trivial trivial Run.refl)

end FormLang.Stage2.HostedCompile.Candidate
