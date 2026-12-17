import FormLang.Stage2.HostedCompileCandidateSuccess

/-!
# Total kind-1 candidate handoff

At `final_image`, no caller-side hypothesis of a valid ELF is required.
The control either reaches the slot 21 request with the exact descriptor,
or halts at status 37, with no proof call and no descriptor write. The
second outcome identifies the first failing word without writing it.
-/
namespace FormLang.Stage2.HostedCompile.Candidate
open ProofDriver SelfHost SelfHost.Stage1

variable {s t : St}

private theorem other (t : St) (kind : t.regs R.kind = 1) : Run B.other t B.halt t [] := by
  have notISA : t.regs R.kind ≠ 2 := by omega
  have notSerial : t.regs R.kind ≠ 3 := by omega
  exact Run.no (decide_eq_false notISA) trivial trivial
    (Run.yes (l := .halt) (decide_eq_true notSerial) trivial trivial Run.refl)

private theorem rejectSize (pre : Input s)
    (bad : s.mem 22020095 ≤ 5248000 ∨ 5489664 < s.mem 22020095) :
    Run B.final_image s B.halt (headerState s) [] ∧ Rejected s (headerState s) := by
  constructor
  · refine Run.silentThen (choose pre) ?_
    rcases bad with low | high
    · exact Run.yes (l := .other) (decide_eq_true low) trivial trivial (other _ pre.kind)
    · have next : ¬ s.mem 22020095 ≤ 5248000 := by omega
      exact Run.no (decide_eq_false next) trivial trivial
        (Run.yes (l := .other) (decide_eq_true high) trivial trivial (other _ pre.kind))
  · refine ⟨elf_status s 0,(elf_saved s 0).trans image_length.symm,elf_isa pre 0,rfl,?_,
      0,.inl ⟨bad,rfl,rfl,rfl⟩,At_nil _ _,elf_frame s 0⟩
    intro r p start w
    simp only [headerState,isaAt,counter,setReg,HostPort.setReg,serve,HostPort.serve,
      store,HostPort.store,p,start,w,ite_false]

private theorem rejectWord (pre : Input s) (lo : 5248000 < s.mem 22020095)
    (hi : s.mem 22020095 ≤ 5489664) (k : Nat) (inside : k < elfLen s)
    (earlier : ∀ i < k, s.mem (22020096+i) ≤ 4294967295)
    (bad : 4294967295 < s.mem (22020096+k)) :
    Run B.final_image s B.halt (elfState s k) [] ∧ Rejected s (elfState s k) := by
  have path := elfPrefix pre lo hi k (Nat.le_of_lt inside) earlier
  rw [ite_eq_left inside] at path
  have small : k < 246784 := by unfold elfLen at inside; omega
  have word : 4294967295 < elfRAM s k (22020096+k) := by rw [elf_source pre]; exact bad
  have stop := Run.silentThen path (show Run B.copy_elf (elfState s k) B.halt (elfState s k) []
    from Run.yes (l := .other) (decide_eq_true word) (elf_read_safe s small) trivial (other _ pre.kind))
  have partialCopy : At (elfRAM s k) 3700000 (read s.mem 22020096 k) := write_at
  exact ⟨stop,elf_status s k,(elf_saved s k).trans image_length.symm,elf_isa pre k,rfl,elf_regs s k,
    k,.inr ⟨lo,hi,inside,earlier,bad,rfl,elf_w s k⟩,partialCopy,elf_frame s k⟩

private theorem scan (s : St) (n : Nat) :
    (∀ i < n, s.mem (22020096+i) ≤ 4294967295) ∨
    ∃ k < n, (∀ i < k, s.mem (22020096+i) ≤ 4294967295) ∧ 4294967295 < s.mem (22020096+k) := by
  induction n with
  | zero => exact .inl fun i hi => False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    rcases ih with valid | ⟨k,lt,earlier,bad⟩
    · by_cases last : s.mem (22020096+n) ≤ 4294967295
      · left
        intro i hi
        by_cases eq : i = n
        · subst i; exact last
        · exact valid i (by omega)
      · exact .inr ⟨n,Nat.lt_succ_self n,valid,Nat.lt_of_not_ge last⟩
    · exact .inr ⟨k,Nat.lt_succ_of_lt lt,earlier,bad⟩

theorem Rejected.invalid (r : Rejected s t) : ¬ Valid s := by
  rintro ⟨lo,hi,words⟩
  obtain ⟨k,reason,_,_⟩ := r.stopped
  rcases reason with ⟨bad,_⟩ | ⟨_,_,inside,_,bad,_⟩
  · omega
  · exact Nat.not_lt_of_le (words k inside) bad

/-- Exhaustive on arbitrary compiler memory, including an absent scalar
end pointer, both size boundaries and a malformed word at any position. -/
theorem run (pre : Input s) :
    (∃ t, Run B.final_image s B.before_487 t [] ∧ Copied s t) ∨
    (∃ t, Run B.final_image s B.halt t [] ∧ Rejected s t) := by
  by_cases lo : 5248000 < s.mem 22020095
  · by_cases hi : s.mem 22020095 ≤ 5489664
    · rcases scan s (elfLen s) with good | ⟨k,inside,earlier,bad⟩
      · exact .inl (success pre ⟨lo,hi,good⟩)
      · exact .inr ⟨_,rejectWord pre lo hi k inside earlier bad⟩
    · exact .inr ⟨_,rejectSize pre (.inr (Nat.lt_of_not_ge hi))⟩
  · exact .inr ⟨_,rejectSize pre (.inl (Nat.le_of_not_lt lo))⟩

theorem failure (pre : Input s) (bad : ¬ Valid s) :
    ∃ t, Run B.final_image s B.halt t [] ∧ Rejected s t := by
  rcases run pre with ⟨_,_,yes⟩ | stop
  · exact False.elim (bad yes.valid)
  · exact stop

end FormLang.Stage2.HostedCompile.Candidate
