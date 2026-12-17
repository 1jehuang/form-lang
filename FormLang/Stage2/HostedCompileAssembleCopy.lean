import FormLang.Stage2.HostedCompileAssembleInput

/-!
# Plan and Sys output loops of `bootstrap/compile.form`

`save_plan` tests before copying and permits a zero-length vector plan.
`assemble_output` is post-tested and may halt at either byte guard. Only the
valid prefix is then written, without clearing the remainder of the host span.
-/
namespace FormLang.Stage2.HostedCompile.Assemble
open SelfHost SelfHost.Stage1 ProofDriver

variable {m : RAM} {ws cs : List Nat} {i : Nat}

private theorem planStep (s : St) (m : RAM) (i : Nat) (serial : s.regs R.serial = 17825792)
    (small : i < 65536) (ne : i ≠ s.regs R.left) :
    Run B.save_plan (counter s m i) B.save_plan
      (counter s (Isa.upd m (8500003+i) (m (s.regs R.serial + i))) (i+1)) [] := by
  have off : 8500003 + i ≠ 9999 := by omega
  have dst : 8500003 + i < 2^64 := by omega
  have wr : 8500003 + i < 33554432 := by omega
  have src : s.regs R.serial + i < 2^64 := by omega
  have rd : s.regs R.serial + i < 33554432 := by omega
  have inc : i+1 < 2^64 := by omega
  rw [← bump]
  exact Run.no (decide_eq_false ne) trivial trivial
    (Run.store off ⟨trivial,trivial,dst⟩ ⟨⟨trivial,trivial,src⟩,rd⟩ wr
      (Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .save_plan) Run.refl)))

private theorem planSuffix (s : St) (serial : s.regs R.serial = 17825792)
    (data : At m (s.regs R.serial + i) ws) (len : i + ws.length = s.regs R.left)
    (bound : s.regs R.left ≤ 65536) :
    Run B.save_plan (counter s m i) B.sys_text
      (counter s (write m (8500003+i) ws) (i + ws.length)) [] := by
  induction ws generalizing m i with
  | nil => exact Run.yes (l := .sys_text) (decide_eq_true len) trivial trivial Run.refl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := At_cons.mp data
    rw [List.length_cons] at len ⊢
    have step := planStep s m i serial (by omega) (by omega)
    rw [head] at step
    apply Run.silentThen step
    rw [write,Nat.add_assoc 8500003,show i + (xs.length+1) = i+1 + xs.length by omega]
    apply ih _ (by omega)
    rw [← Nat.add_assoc]
    exact At_upd_out rest (.inl (by omega))

theorem savePlan (s : St) (serial : s.regs R.serial = 17825792) (data : At m 17825792 ws)
    (len : s.regs R.left = ws.length) (bound : ws.length ≤ 65536) :
    Run B.save_plan (counter s m 0) B.sys_text (counter s (write m 8500003 ws) ws.length) [] := by
  rw [← serial] at data
  simpa only [Nat.zero_add] using
    planSuffix s serial (i := 0) data ((Nat.zero_add _).trans len.symm) (len.symm ▸ bound)

def byte (c : Nat) : Bool := decide (0 < c ∧ c ≤ 255)

def copied (cs : List Nat) : List Nat := cs.takeWhile byte

def textExit (cs : List Nat) : Code := if cs.all byte then B.raw else B.halt

theorem validText (bytes : ∀ c ∈ cs, 0 < c ∧ c ≤ 255) : copied cs = cs ∧ textExit cs = B.raw := by
  have all : ∀ c ∈ cs, byte c = true := fun c h => decide_eq_true (bytes c h)
  have eq := List.takeWhile_append_of_pos (l₂ := []) all
  exact ⟨by simpa only [copied,List.append_nil,List.takeWhile_nil] using eq,
    ite_eq_left (List.all_eq_true.mpr all)⟩

private theorem badStep (s : St) (m : RAM) (i : Nat) (rd : s.regs R.q + i < 33554432)
    (bad : ¬ byte (m (s.regs R.q + i)) = true) :
    Run B.assemble_output (counter s m i) B.halt (counter s m i) [] := by
  have src : s.regs R.q + i < 2^64 := by omega
  by_cases big : m (s.regs R.q + i) > 255
  · exact Run.yes (l := .halt) (decide_eq_true big) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial Run.refl
  have zero : m (s.regs R.q + i) = 0 := by
    simp only [byte,decide_eq_true_eq] at bad
    omega
  exact Run.no (decide_eq_false big) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial
    (Run.yes (l := .halt) (decide_eq_true zero) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial Run.refl)

private theorem textStep (s : St) (m : RAM) (i : Nat) (rd : s.regs R.q + i < 33554432)
    (small : i < 131072) (ok : byte (m (s.regs R.q + i)) = true) :
    Run B.assemble_output (counter s m i) (if i+1 < s.regs R.n then B.assemble_output else B.raw)
      (counter s (Isa.upd m (3500000+i) (m (s.regs R.q + i))) (i+1)) [] := by
  have off : 3500000 + i ≠ 9999 := by omega
  have dst : 3500000 + i < 2^64 := by omega
  have wr : 3500000 + i < 33554432 := by omega
  have src : s.regs R.q + i < 2^64 := by omega
  have inc : i+1 < 2^64 := by omega
  simp only [byte,decide_eq_true_eq] at ok
  obtain ⟨nz,lim⟩ := ok
  rw [← bump]
  refine Run.no (decide_eq_false (Nat.not_lt.mpr lim)) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial
    (Run.no (decide_eq_false (Nat.ne_of_gt nz)) ⟨⟨trivial,trivial,src⟩,rd⟩ trivial
      (Run.store off ⟨trivial,trivial,dst⟩ ⟨⟨trivial,trivial,src⟩,rd⟩ wr
        (Run.assign ⟨trivial,trivial,inc⟩ ?_)))
  split
  · rename_i more
    exact Run.yes (l := .assemble_output) (decide_eq_true more) trivial trivial Run.refl
  · rename_i stop
    exact Run.no (decide_eq_false stop) trivial trivial (Run.label Run.refl)

private theorem textSuffix (s : St) (lo : 17825792 ≤ s.regs R.q) (hi : s.regs R.q ≤ 17891328)
    (data : At m (s.regs R.q + i) cs) (len : i + cs.length = s.regs R.n)
    (bound : s.regs R.n ≤ 131072) :
    Run (if i < s.regs R.n then B.assemble_output else B.raw) (counter s m i) (textExit cs)
      (counter s (write m (3500000+i) (copied cs)) (i + (copied cs).length)) [] := by
  induction cs generalizing m i with
  | nil =>
    rw [ite_eq_right (show ¬ i < s.regs R.n from Nat.not_lt.mpr (Nat.le_of_eq len.symm))]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := At_cons.mp data
    rw [List.length_cons] at len
    rw [ite_eq_left (show i < s.regs R.n by omega)]
    by_cases ok : byte x = true
    · have step := textStep s m i (by omega) (by omega) (by rw [head]; exact ok)
      rw [head] at step
      apply Run.silentThen step
      have copy : copied (x :: xs) = x :: copied xs := List.takeWhile_cons_of_pos ok
      have exit : textExit (x :: xs) = textExit xs := by simp only [textExit,List.all_cons,ok,Bool.true_and]
      rw [exit,copy,write,Nat.add_assoc 3500000,List.length_cons,
        show i + ((copied xs).length+1) = i+1 + (copied xs).length by omega]
      apply ih _ (by omega)
      rw [← Nat.add_assoc]
      exact At_upd_out rest (.inl (by omega))
    · have copy : copied (x :: xs) = [] := List.takeWhile_cons_of_neg ok
      have exit : textExit (x :: xs) = B.halt := by simp [textExit,ok]
      rw [copy,exit]
      exact badStep s m i (by omega) (by rw [head]; exact ok)

/-- `q` names the start of the nonempty text. Every byte is checked in
place, before the store that could overwrite an old source word. -/
theorem copyOutput (s : St) (lo : 17825792 ≤ s.regs R.q) (hi : s.regs R.q ≤ 17891328)
    (data : At m (s.regs R.q) cs) (len : s.regs R.n = cs.length)
    (pos : 0 < cs.length) (bound : cs.length ≤ 131072) :
    Run B.assemble_output (counter s m 0) (textExit cs)
      (counter s (write m 3500000 (copied cs)) (copied cs).length) [] := by
  simpa only [len,ite_eq_left pos,Nat.zero_add] using
    textSuffix s lo hi (i := 0) data ((Nat.zero_add _).trans len.symm) (len.symm ▸ bound)

end FormLang.Stage2.HostedCompile.Assemble
