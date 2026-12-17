import FormLang.Stage2.HostedCompileSnapshotCheck

/-! The two post-tested copies in `compile.form` lines 98-113. Both advance
`p` and `free`, in opposite instruction orders. Their bounds and exits are
different. Only the shared suffix induction abstracts over those choices. -/
namespace FormLang.Stage2.HostedCompile.RootCopy.Copy
open ProofDriver (RAM write)
open ProofJobs (Cells)
open SelfHost SelfHost.Stage1

variable {s : St} {m : RAM} {p f : Nat} {xs : Cells}

def moving (s : St) (m : RAM) (p f : Nat) := setReg (setReg (serve s m) R.free f) R.p p

private theorem setP (s : St) (m : RAM) (p f v : Nat) :
    setReg (moving s m p f) R.p v = moving s m v f := by
  refine NamedScalar.State.ext ?_ rfl
  funext a
  by_cases hp : a = R.p <;> simp [moving,setReg,HostPort.setReg,hp]

private theorem setFree (s : St) (m : RAM) (p f v : Nat) :
    setReg (moving s m p f) R.free v = moving s m p v := by
  refine NamedScalar.State.ext ?_ rfl
  funext a
  by_cases hp : a = R.p
  · subst a; rfl
  · by_cases hf : a = R.free
    · subst a; rfl
    · simp [moving,setReg,HostPort.setReg,hp,hf]

theorem write_append (m : RAM) (f : Nat) (xs ys : Cells) :
    write m f (xs ++ ys) = write (write m f xs) (f + xs.length) ys := by
  induction xs generalizing m f with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,write,write,ih,List.length_cons,
      show f + (xs.length+1) = f+1 + xs.length by omega]

private inductive Part | stem | body

private def Part.loop : Part → Code
  | .stem => B.stem_copy
  | .body => B.body_copy

private def Part.stop (k : Part) (s : St) : Nat := match k with
  | .stem => s.regs R.ext
  | .body => 3500000 + s.regs R.n

/-- The fall-through suffix starts with the store of the field terminator. -/
private def Part.exit (k : Part) := k.loop.drop 4

private theorem step (k : Part) (inside : p < k.stop s) (hi : k.stop s ≤ 10000000)
    (lo : 400000 ≤ f) (room : f < 2497152) :
    Run k.loop (moving s m p f) (if p+1 < k.stop s then k.loop else k.exit)
      (moving s (Isa.upd m f (m p)) (p+1) (f+1)) [] := by
  have rd : p < 33554432 := by omega
  have off : f ≠ 9999 := by omega
  have wr : f < 33554432 := by omega
  have inc : p+1 < 2^64 := by omega
  have add : f+1 < 2^64 := by omega
  have endPtr : k.stop s < 2^64 := by omega
  cases k with
  | stem =>
    refine Run.store off trivial ⟨trivial,rd⟩ wr ?_
    refine Run.assign ⟨trivial,trivial,add⟩ (Run.assign ⟨trivial,trivial,inc⟩ ?_)
    change Run _ (setReg (setReg (moving s (Isa.upd m f (m p)) p f) R.free (f+1)) R.p (p+1)) _ _ _
    rw [setFree,setP]
    split
    · rename_i more
      exact Run.yes (l := .stem_copy) (decide_eq_true more) trivial trivial Run.refl
    · rename_i stop
      exact Run.no (decide_eq_false stop) trivial trivial Run.refl
  | body =>
    refine Run.store off trivial ⟨trivial,rd⟩ wr ?_
    refine Run.assign ⟨trivial,trivial,inc⟩ (Run.assign ⟨trivial,trivial,add⟩ ?_)
    change Run _ (setReg (setReg (moving s (Isa.upd m f (m p)) p f) R.p (p+1)) R.free (f+1)) _ _ _
    rw [setP,setFree]
    split
    · rename_i more
      exact Run.yes (l := .body_copy) (decide_eq_true more) trivial ⟨trivial,trivial,endPtr⟩ Run.refl
    · rename_i stop
      exact Run.no (decide_eq_false stop) trivial ⟨trivial,trivial,endPtr⟩ Run.refl

private theorem suffix (k : Part) (data : At m p xs) (endPtr : p + xs.length = k.stop s)
    (hi : k.stop s ≤ 10000000) (lo : 400000 ≤ f) (room : f + xs.length < 2497152)
    (apart : p + xs.length ≤ f ∨ f + xs.length ≤ p) :
    Run (if p < k.stop s then k.loop else k.exit) (moving s m p f) k.exit
      (moving s (write m f xs) (p + xs.length) (f + xs.length)) [] := by
  induction xs generalizing m p f with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at endPtr
    rw [ite_eq_right (show ¬ p < k.stop s by omega)]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    rw [List.length_cons] at endPtr room apart ⊢
    have inside : p < k.stop s := by omega
    have one := step (m := m) k inside hi lo (by omega)
    rw [head] at one
    rw [ite_eq_left inside]
    apply Run.silentThen one
    rw [write,show p + (xs.length+1) = p+1 + xs.length by omega,
      show f + (xs.length+1) = f+1 + xs.length by omega]
    exact ih (At_upd_out tail (by omega)) (by omega) (by omega) (by omega) (by omega)

theorem stem (data : At m p xs) (more : xs ≠ []) (endPtr : p + xs.length = s.regs R.ext)
    (hi : s.regs R.ext ≤ 10000000) (room : 400000 + xs.length < 2497152)
    (apart : p + xs.length ≤ 400000 ∨ 400000 + xs.length ≤ p) :
    Run B.stem_copy (moving s m p 400000) B.body_copy
      (moving s (write m 400000 (xs ++ [0])) 3500000 (400000 + xs.length + 1)) [] := by
  have loop := suffix .stem (s := s) data endPtr hi (Nat.le_refl _) room apart
  have start : p < Part.stem.stop s := by
    have := List.length_pos_iff.mpr more
    change p < s.regs R.ext; omega
  rw [ite_eq_left start] at loop
  apply Run.silentThen loop
  let f := 400000 + xs.length
  have off : f ≠ 9999 := by unfold f; omega
  have wr : f < 33554432 := by unfold f; omega
  have inc : f+1 < 2^64 := by unfold f; omega
  rw [write_append]
  refine Run.store off trivial trivial wr (Run.assign ⟨trivial,trivial,inc⟩ ?_)
  refine Run.assign trivial (Run.label ?_)
  change Run B.body_copy (setReg (setReg (moving s (Isa.upd (write m 400000 xs) f 0)
    (p + xs.length) f) R.free (f+1)) R.p 3500000) _ _ _
  rw [setFree,setP]
  exact Run.refl

theorem body (data : At m 3500000 xs) (more : xs ≠ []) (len : s.regs R.n = xs.length)
    (cap : xs.length ≤ 131072) (lo : 400000 ≤ f) (room : f + xs.length < 2497152) :
    Run B.body_copy (moving s m 3500000 f) B.resolve
      (setReg (moving s (write m f (xs ++ [0])) (3500000 + xs.length) (f + xs.length + 1))
        R.left (s.regs R.budget - xs.length)) [] := by
  have endPtr : 3500000 + xs.length = Part.body.stop s := congrArg (3500000 + ·) len.symm
  have loop := suffix .body data endPtr (by omega) lo room (.inr (by omega))
  have start : 3500000 < Part.body.stop s := by have := List.length_pos_iff.mpr more; omega
  rw [ite_eq_left start] at loop
  apply Run.silentThen loop
  have off : f + xs.length ≠ 9999 := by omega
  have wr : f + xs.length < 33554432 := by omega
  have inc : f + xs.length + 1 < 2^64 := by omega
  rw [write_append]
  refine Run.store off trivial trivial wr (Run.assign ⟨trivial,trivial,inc⟩ ?_)
  refine Run.assign ⟨trivial,trivial⟩ (Run.label ?_)
  change Run B.resolve (setReg (setReg (moving s (Isa.upd (write m f xs) (f + xs.length) 0)
    (3500000 + xs.length) (f + xs.length)) R.free (f + xs.length + 1))
    R.left (s.regs R.budget - s.regs R.n)) _ _ _
  rw [setFree,len]
  exact Run.refl

end FormLang.Stage2.HostedCompile.RootCopy.Copy
