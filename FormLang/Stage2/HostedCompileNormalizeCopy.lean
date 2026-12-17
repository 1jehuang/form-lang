import FormLang.Stage2.HostedCompileAssembleInput

/-! The two post-tested copies in `compile.form` lines 227-230 and 238-241.
Both consume the whole counted span, including the separator and final NUL.
Only the direction of the transfer and the branch target change. -/
namespace FormLang.Stage2.HostedCompile.Normalize
open SelfHost SelfHost.Stage1 ProofDriver
open Assemble (counter bump)

variable {s : St} {m : RAM} {xs : List Nat} {i : Nat}

private inductive Copy | save | restore

private def Copy.label : Copy → Label
  | .save => .save
  | .restore => .restore

private def Copy.exit : Copy → Code
  | .save => B.before_231
  | .restore => B.before_242

private def Copy.src (k : Copy) (s : St) := match k with
  | .save => s.regs R.serial
  | .restore => 800000

private def Copy.dst (k : Copy) (s : St) := match k with
  | .save => 800000
  | .restore => s.regs R.dst

private theorem back (l : Label) (tail : Code) (s : St) :
    Run (.branch ⟨.reg R.p, .lt, .reg R.w⟩ l.bytes :: tail) s
      (if s.regs R.p < s.regs R.w then l.cursor else tail) s [] := by
  split
  · rename_i more
    exact Run.yes (l := l) (decide_eq_true more) trivial trivial Run.refl
  · rename_i done
    exact Run.no (decide_eq_false done) trivial trivial Run.refl

private theorem step (k : Copy) (rd : k.src s + i < 33554432)
    (lo : 9999 < k.dst s) (wr : k.dst s + i < 33554432) :
    Run k.label.cursor (counter s m i) (if i+1 < s.regs R.w then k.label.cursor else k.exit)
      (counter s (Isa.upd m (k.dst s + i) (m (k.src s + i))) (i+1)) [] := by
  have off : k.dst s + i ≠ 9999 := by omega
  have src : k.src s + i < 2^64 := by omega
  have dst : k.dst s + i < 2^64 := by omega
  have inc : i+1 < 2^64 := by omega
  rw [← bump]
  have branch := back k.label k.exit (setReg (store (counter s m i) (k.dst s + i)
    (m (k.src s + i))) R.p (i+1))
  cases k <;> exact Run.store off ⟨trivial,trivial,dst⟩ ⟨⟨trivial,trivial,src⟩,rd⟩ wr
    (Run.assign ⟨trivial,trivial,inc⟩ branch)

private theorem suffix (k : Copy) (data : At m (k.src s + i) xs)
    (len : i + xs.length = s.regs R.w) (rd : k.src s + s.regs R.w ≤ 33554432)
    (lo : 9999 < k.dst s) (wr : k.dst s + s.regs R.w ≤ 33554432)
    (apart : k.src s + s.regs R.w ≤ k.dst s ∨ k.dst s + s.regs R.w ≤ k.src s) :
    Run (if i < s.regs R.w then k.label.cursor else k.exit) (counter s m i) k.exit
      (counter s (write m (k.dst s + i) xs) (s.regs R.w)) [] := by
  induction xs generalizing m i with
  | nil =>
    have eq : i = s.regs R.w := len
    subst i
    rw [ite_eq_right (Nat.lt_irrefl _)]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    rw [List.length_cons] at len
    rw [ite_eq_left (show i < s.regs R.w by omega)]
    have one := step (m := m) (i := i) k (by omega) lo (by omega)
    rw [head] at one
    apply Run.silentThen one
    rw [write,Nat.add_assoc (k.dst s)]
    apply ih _ (by omega)
    rw [← Nat.add_assoc]
    exact At_upd_out tail (by omega)

theorem save (s : St) (serial : s.regs R.serial = 17825792) (data : At m 17825792 xs)
    (len : s.regs R.w = xs.length) (pos : 0 < xs.length) (cap : xs.length ≤ 786434) :
    Run B.save (counter s m 0) B.before_231 (counter s (write m 800000 xs) xs.length) [] := by
  have src : Copy.save.src s = 17825792 := serial
  have dst : Copy.save.dst s = 800000 := rfl
  rw [← src] at data
  have path := suffix .save (s := s) (i := 0) data ((Nat.zero_add _).trans len.symm)
    (by omega) (by omega) (by omega) (by omega)
  rw [len,ite_eq_left pos] at path
  exact path

theorem restore (s : St) (dest : s.regs R.dst = 25277216) (data : At m 800000 xs)
    (len : s.regs R.w = xs.length) (pos : 0 < xs.length) (cap : xs.length ≤ 786434) :
    Run B.restore (counter s m 0) B.before_242 (counter s (write m 25277216 xs) xs.length) [] := by
  have src : Copy.restore.src s = 800000 := rfl
  have dst : Copy.restore.dst s = 25277216 := dest
  have path := suffix .restore (s := s) (i := 0) data ((Nat.zero_add _).trans len.symm)
    (by omega) (by omega) (by omega) (by omega)
  rw [len,ite_eq_left pos,dst] at path
  exact path

end FormLang.Stage2.HostedCompile.Normalize
