import FormLang.Stage2.HostedCompileCandidateISA

/-! Slot 23, lines 435 to 450. `elfRAM s k` is the complete memory
immediately before loading word `k`, or immediately after the loop for
`k = elfLen s`. The guard on each individual word is tested *before* its
store, and no assumption is made on dirty tail words. -/
namespace FormLang.Stage2.HostedCompile.Candidate
open ProofDriver SelfHost SelfHost.Stage1

/-- Cursors at the two endpoint comparisons and after the final loop branch. -/
def guards := B.elf.drop 3
def elfDone := B.copy_elf.drop 4

def headerState (s : St) : St :=
  let start := store (isaAt s (s.regs R.w) (s.regs R.w)) 75 37
  setReg (setReg start R.start 22020096) R.w (s.mem 22020095)

def elfRAM (s : St) (i : Nat) : RAM :=
  write (Isa.upd (isaRAM s (s.regs R.w)) 75 37) 3700000 (read s.mem 22020096 i)

def elfState (s : St) (i : Nat) : St :=
  counter (setReg (headerState s) R.w (elfLen s)) (elfRAM s i) i

variable {s : St} {i : Nat}

theorem elf_frame (s : St) (i a : Nat) (status : a ≠ 75) (saved : a ≠ 76)
    (isa : a < 2100000 ∨ 2100000 + s.regs R.w ≤ a) (elf : a < 3700000 ∨ 3700000 + i ≤ a) :
    elfRAM s i a = s.mem a := by
  rw [elfRAM,write_out (by rwa [read_length]),Isa.upd,ite_eq_right status]
  exact isa_frame s _ _ saved isa

theorem elf_status (s : St) (i : Nat) : elfRAM s i 75 = 37 := by
  rw [elfRAM,write_out (.inl (by decide))]
  rfl

theorem elf_saved (s : St) (i : Nat) : elfRAM s i 76 = s.regs R.w := by
  rw [elfRAM,write_out (.inl (by decide)),Isa.upd,ite_eq_right (by decide),
    isaRAM,write_out (.inl (by decide))]
  rfl

theorem elf_isa (pre : Input s) (i : Nat) : At (elfRAM s i) 2100000 (image s) := by
  have n := pre.bound
  exact write_preserves (At_upd_out (show At (isaRAM s (s.regs R.w)) 2100000 (image s)
    from write_at) (.inl (by decide))) (.inl (by rw [image_length]; omega))

theorem elf_source (pre : Input s) (i : Nat) :
    elfRAM s i (22020096+i) = s.mem (22020096+i) := by
  have n := pre.bound
  exact elf_frame s i _ (by omega) (by omega) (.inr (by omega)) (.inr (by omega))

private theorem selectElf (s : St) (kind : s.regs R.kind = 1) : Run B.choose s B.elf s [] :=
  Run.yes (l := .elf) (decide_eq_true kind) trivial trivial Run.refl

private theorem loadHeader (s : St) : Run B.elf s guards
    (setReg (setReg (store s 75 37) R.start (16777216+5242880)) R.w
      ((store s 75 37).mem (16777216+5242880-1))) [] := by
  have start : 16777216 + 5242880 < 2^64 := by decide
  have rd : 16777216 + 5242880 - 1 < 33554432 := by decide
  exact Run.slot (Run.assign ⟨trivial,trivial,start⟩ (Run.assign ⟨⟨trivial,trivial⟩,rd⟩ Run.refl))

/-- The kind-1 `choose` edge bypasses both non-ELF branches. The loaded
end pointer is from the original guest memory, despite both prior writes. -/
theorem choose (pre : Input s) : Run B.final_image s guards (headerState s) [] := by
  have n := pre.bound
  have endPtr := isa_frame s (s.regs R.w) 22020095 (by decide) (.inr (by omega))
  have path := loadHeader (isaAt s (s.regs R.w) (s.regs R.w))
  refine Run.silentThen (isa pre) (Run.silentThen (selectElf _ pre.kind) ?_)
  unfold headerState
  rw [← endPtr]
  exact path

private theorem elfInit (s : St) (lo : 5248000 < s.mem 22020095) (hi : s.mem 22020095 ≤ 5489664) :
    Run guards (headerState s) B.copy_elf (elfState s 0) [] :=
  Run.no (decide_eq_false (Nat.not_le_of_lt lo)) trivial trivial
    (Run.no (decide_eq_false (Nat.not_lt_of_le hi)) trivial trivial
      (Run.assign ⟨trivial,trivial⟩ (Run.assign trivial (Run.label Run.refl))))

theorem elf_read_safe (s : St) (small : i < 246784) :
    HostPort.SafeExpr (b := true) (.load (.bin (.reg R.start) .add (.reg R.p))) (elfState s i) :=
  ⟨⟨trivial,trivial,show 22020096+i < 2^64 by omega⟩,show 22020096+i < 33554432 by omega⟩

private theorem elfAdvance (pre : Input s) (i : Nat) :
    setReg (store (elfState s i) (3700000+i) (elfRAM s i (22020096+i))) R.p (i+1) =
      elfState s (i+1) := by
  rw [elf_source pre]
  change setReg (counter (setReg (headerState s) R.w (elfLen s))
    (Isa.upd (elfRAM s i) (3700000+i) (s.mem (22020096+i))) i) R.p (i+1) = _
  rw [advance,elfState,elfRAM,elfRAM,write_step]

private def branchCode := B.copy_elf.drop 3

private theorem elfBranch (s : St) (p w : Nat) (pos : s.regs R.p = p) (len : s.regs R.w = w) :
    Run branchCode s (if p < w then B.copy_elf else elfDone) s [] := by
  rw [← pos,← len]
  split
  · rename_i more
    exact Run.yes (l := .copy_elf) (decide_eq_true more) trivial trivial Run.refl
  · rename_i stop
    exact Run.no (decide_eq_false stop) trivial trivial Run.refl

private theorem elfPath (pre : Input s) (small : i < 246784)
    (word : s.mem (22020096+i) ≤ 4294967295) :
    Run B.copy_elf (elfState s i) branchCode (elfState s (i+1)) [] := by
  have val : elfRAM s i (22020096+i) ≤ 4294967295 := by rw [elf_source pre]; exact word
  have off : 3700000+i ≠ 9999 := by omega
  have add : 3700000+i < 2^64 := by omega
  have wr : 3700000+i < 33554432 := by omega
  have inc : i+1 < 2^64 := by omega
  have safe := elf_read_safe s small
  rw [← elfAdvance pre]
  exact Run.no (decide_eq_false (Nat.not_lt_of_le val)) safe trivial
    (Run.store off ⟨trivial,trivial,add⟩ safe wr (Run.assign ⟨trivial,trivial,inc⟩ Run.refl))

theorem elf_w (s : St) (i : Nat) : (elfState s i).regs R.w = elfLen s := by
  have away : R.w ≠ R.p := by decide
  simp only [elfState,counter,setReg,serve,HostPort.setReg,HostPort.serve,away,ite_false,ite_true]

private theorem elfStep (pre : Input s) (small : i < 246784)
    (word : s.mem (22020096+i) ≤ 4294967295) :
    Run B.copy_elf (elfState s i) (if i+1 < elfLen s then B.copy_elf else elfDone)
      (elfState s (i+1)) [] :=
  Run.silentThen (elfPath pre small word) (elfBranch _ (i+1) (elfLen s) rfl (elf_w s _))

/-- The same prefix proof supports a completed copy and a first failure,
without reading a single word beyond the prefix to get there. -/
theorem elfPrefix (pre : Input s) (lo : 5248000 < s.mem 22020095) (hi : s.mem 22020095 ≤ 5489664)
    (k : Nat) (cap : k ≤ elfLen s) (valid : ∀ i < k, s.mem (22020096+i) ≤ 4294967295) :
    Run B.final_image s (if k < elfLen s then B.copy_elf else elfDone) (elfState s k) [] := by
  have size : 5120 < elfLen s ∧ elfLen s ≤ 246784 := by unfold elfLen; omega
  induction k with
  | zero =>
    rw [ite_eq_left (show 0 < elfLen s by omega)]
    exact Run.silentThen (choose pre) (elfInit s lo hi)
  | succ k ih =>
    have path := ih (by omega) (fun i lt => valid i (by omega))
    rw [ite_eq_left (show k < elfLen s by omega)] at path
    exact Run.silentThen path (elfStep pre (by omega) (valid k (Nat.lt_succ_self k)))

theorem copy (pre : Input s) (ok : Valid s) :
    Run B.final_image s elfDone (elfState s (elfLen s)) [] := by
  have path := elfPrefix pre ok.1 ok.2.1 (elfLen s) (Nat.le_refl _) ok.2.2
  rw [ite_eq_right (Nat.lt_irrefl _)] at path
  exact path

end FormLang.Stage2.HostedCompile.Candidate
