import FormLang.Stage2.HostedCompileJobsSpec

/-! The `find_end` loop reads until the first NUL, copying each word twice.
The `save_job` loop instead consumes the exact remaining length, so job
separators (also NULs) are copied. Both run on the actual slot 23 cursors. -/
namespace FormLang.Stage2.HostedCompile.Jobs.Copy
open SelfHost SelfHost.Stage1
open ProofDriver (RAM write)
open ProofJobs (Cells)

variable {s : St} {m : RAM} {i q : Nat} {xs : Cells}

/-- The second store of an iteration can be moved past the remaining
first stores. The two contiguous writes then describe *all* changed RAM. -/
private theorem commute (m : RAM) (x : Nat) {a b : Nat} (apart : a + xs.length ≤ b) :
    write (Isa.upd m b x) a xs = Isa.upd (write m a xs) b x := by
  induction xs generalizing m a with
  | nil => rfl
  | cons y ys ih =>
    rw [List.length_cons] at apart
    have swap : Isa.upd (Isa.upd m b x) a y = Isa.upd (Isa.upd m a y) b x := by
      funext k
      by_cases hit : k = a
      · subst k
        simp [Isa.upd,show a ≠ b by omega]
      · simp [Isa.upd,hit]
    rw [write,write,swap,ih _ (by omega)]

/-- `i` is the number of program words already read. `p` includes the tag. -/
def scanning (s : St) (m : RAM) (i : Nat) := setReg (serve s m) R.p (i+1)

private theorem advance (s : St) (m : RAM) (i x : Nat)
    (apart : s.regs R.serial + (i+1) ≠ 800000+i) :
    setReg (store (store (scanning s m i) (800000+i) x) (3500000+i)
        (Isa.upd m (800000+i) x (s.regs R.serial + (i+1)))) R.p (i+1+1) =
      scanning s (Isa.upd (Isa.upd m (800000+i) x) (3500000+i)
        (m (s.regs R.serial + (i+1)))) (i+1) := by
  rw [show Isa.upd m (800000+i) x (s.regs R.serial + (i+1)) =
    m (s.regs R.serial + (i+1)) from ite_eq_right apart]
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases hp : r = R.p <;> simp [scanning,setReg,store,serve,HostPort.setReg,
    HostPort.store,HostPort.serve,hp]

private theorem one (serial : s.regs R.serial = 16777216 + 1048576)
    (more : i+1 < s.regs R.w) (cap : i ≤ 131072)
    (byte : 1 ≤ m (s.regs R.serial + (i+1)) ∧ m (s.regs R.serial + (i+1)) ≤ 255) :
    Run B.find_end (scanning s m i) B.find_end
      (scanning s (Isa.upd (Isa.upd m (800000+i) (m (s.regs R.serial + (i+1))))
        (3500000+i) (m (s.regs R.serial + (i+1)))) (i+1)) [] := by
  have bound : ¬ i+1 > 131073 := by omega
  have src : s.regs R.serial + (i+1) < 2^64 := by omega
  have rd : s.regs R.serial + (i+1) < 33554432 := by omega
  have nz : m (s.regs R.serial + (i+1)) ≠ 0 := by omega
  have a : 800000 + (i+1) < 2^64 := by omega
  have b : 3500000 + (i+1) < 2^64 := by omega
  have off : 800000+i ≠ 9999 := by omega
  have off' : 3500000+i ≠ 9999 := by omega
  have lo : 800000+i < 33554432 := by omega
  have hi : 3500000+i < 33554432 := by omega
  have inc : i+1+1 < 2^64 := by omega
  rw [← advance s m i _ (by omega)]
  refine Run.no (decide_eq_false (Nat.not_le.mpr more)) trivial trivial ?_
  refine Run.no (decide_eq_false bound) trivial trivial ?_
  refine Run.no (decide_eq_false nz) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr byte.2)) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial ?_
  refine Run.store off ⟨⟨trivial,trivial,a⟩,trivial⟩ ⟨⟨trivial,trivial,src⟩,rd⟩ lo ?_
  refine Run.store off' ⟨⟨trivial,trivial,b⟩,trivial⟩ ⟨⟨trivial,trivial,src⟩,rd⟩ hi ?_
  exact Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .find_end) Run.refl)

theorem scan (serial : s.regs R.serial = 16777216 + 1048576)
    (data : At m (s.regs R.serial + (i+1)) (xs ++ [0]))
    (text : ∀ c ∈ xs, 1 ≤ c ∧ c ≤ 255)
    (more : i + xs.length + 1 < s.regs R.w) (cap : i + xs.length ≤ 131072) :
    Run B.find_end (scanning s m i) B.split
      (scanning s (write (write m (800000+i) xs) (3500000+i) xs) (i + xs.length)) [] := by
  induction xs generalizing m i with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at cap
    have bound : ¬ i+1 > 131073 := Nat.not_lt.mpr (Nat.succ_le_succ cap)
    have src : s.regs R.serial + (i+1) < 2^64 := by omega
    have rd : s.regs R.serial + (i+1) < 33554432 := by omega
    have nul : m (s.regs R.serial + (i+1)) = 0 := (At_cons.mp data).1
    exact Run.no (decide_eq_false (Nat.not_le.mpr more)) trivial trivial
      (Run.no (decide_eq_false bound) trivial trivial
        (Run.yes (l := .split) (decide_eq_true nul) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial Run.refl))
  | cons c cs ih =>
    rw [List.cons_append,At_cons] at data
    rw [List.length_cons] at more cap ⊢
    obtain ⟨byte,rest⟩ := List.forall_mem_cons.mp text
    have first := one (m := m) (i := i) serial (by omega) (by omega) (by rw [data.1]; exact byte)
    rw [data.1] at first
    apply Run.silentThen first
    rw [write,write,← commute _ _ (by omega),show i + (cs.length+1) = i+1+cs.length by omega]
    apply ih _ rest (by omega) (by omega)
    exact At_upd_out (At_upd_out data.2 (.inl (by omega))) (.inl (by omega))

/-- In `save_job`, `p` is a serial-relative offset and `q` an absolute host address. -/
def saving (s : St) (m : RAM) (i q : Nat) := setReg (setReg (serve s m) R.p i) R.q q

private theorem bump (s : St) (m : RAM) (i q x : Nat) :
    setReg (setReg (store (saving s m i q) q x) R.p (i+1)) R.q (q+1) =
      saving s (Isa.upd m q x) (i+1) (q+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases hp : r = R.p <;> by_cases hq : r = R.q <;>
    simp [saving,setReg,store,serve,HostPort.setReg,HostPort.store,HostPort.serve,hp,hq]

private theorem saveOne (serial : s.regs R.serial = 16777216 + 1048576) (ne : i ≠ s.regs R.w)
    (cap : i < 1048576) (lo : 1000000 ≤ q) (hi : q < 2048576)
    (ascii : m (s.regs R.serial + i) ≤ 127) :
    Run B.save_job (saving s m i q) B.save_job
      (saving s (Isa.upd m q (m (s.regs R.serial + i))) (i+1) (q+1)) [] := by
  have src : s.regs R.serial + i < 2^64 := by omega
  have rd : s.regs R.serial + i < 33554432 := by omega
  have off : q ≠ 9999 := by omega
  have dst : q < 33554432 := by omega
  have inc : i+1 < 2^64 := by omega
  have next : q+1 < 2^64 := by omega
  rw [← bump]
  refine Run.no (decide_eq_false ne) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_lt.mpr ascii)) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial ?_
  exact Run.store off trivial ⟨⟨trivial,trivial,src⟩,rd⟩ dst
    (Run.assign ⟨trivial,trivial,inc⟩ (Run.assign ⟨trivial,trivial,next⟩ (Run.jump (l := .save_job) Run.refl)))

theorem save (serial : s.regs R.serial = 16777216 + 1048576)
    (data : At m (s.regs R.serial + i) xs) (ascii : ∀ c ∈ xs, c ≤ 127)
    (len : i + xs.length = s.regs R.w) (cap : s.regs R.w ≤ 1048576)
    (lo : 1000000 ≤ q) (hi : q + xs.length ≤ 2048576) :
    Run B.save_job (saving s m i q) B.assembled
      (saving s (write m q xs) (i + xs.length) (q + xs.length)) [] := by
  induction xs generalizing m i q with
  | nil => exact Run.yes (l := .assembled) (decide_eq_true len) trivial trivial Run.refl
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp ascii
    rw [List.length_cons] at len hi ⊢
    have first := saveOne (m := m) (i := i) serial (by omega) (by omega) lo (by omega)
      (by rw [head]; exact small)
    rw [head] at first
    apply Run.silentThen first
    rw [write,show i + (cs.length+1) = i+1+cs.length by omega,
      show q + (cs.length+1) = q+1+cs.length by omega]
    exact ih (At_upd_out tail (.inl (by omega))) rest (by omega) (by omega) (by omega)

end FormLang.Stage2.HostedCompile.Jobs.Copy
