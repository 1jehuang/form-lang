import FormLang.Stage2.HostedCompileSnapshotSpec

/-! `compile.form` lines 81-90. The pass bit takes precedence over length.
An empty successful read leaves `p` alone. For a NUL in nonempty data the
pointer is on that *first* NUL, not one past it or on the end of the file. -/
namespace FormLang.Stage2.HostedCompile.RootCopy
open ProofInbox (Path Root)
open ProofJobs (Cells)
open SelfHost SelfHost.Stage1

variable {s : St} {path : Path} {r : Root} {src : Cells} {n p : Nat}

def counted (s : St) (n : Nat) := setReg (store s 75 21) R.n n

def checking (s : St) (n p : Nat) := setReg (counted s n) R.p p

theorem failed (bad : s.mem 50005 ≠ 1) : Run B.after_80 s B.halt (store s 75 64) [] :=
  Run.slot (Run.yes (l := .halt) (decide_eq_true bad)
    ⟨trivial,show 50005 < 33554432 by decide⟩ trivial Run.refl)

private theorem diagnostic (s : St) : store (store s 75 64) 75 21 = store s 75 21 := by
  refine NamedScalar.State.ext rfl ?_
  funext a
  by_cases eq : a = 75 <;> simp [store,HostPort.store,Isa.upd,eq]

private theorem header (pass : s.mem 50005 = 1) (len : s.mem 50006 = n) :
    Run B.after_80 s (if n = 0 then B.halt else B.check_root)
      (if n = 0 then counted s n else checking s n 3500000) [] := by
  refine Run.slot (Run.no (decide_eq_false (fun ne => ne pass))
    ⟨trivial,show 50005 < 33554432 by decide⟩ trivial ?_)
  refine Run.slot (Run.assign ⟨trivial,show 50006 < 33554432 by decide⟩ ?_)
  change Run _ (setReg (store (store s 75 64) 75 21) R.n (s.mem 50006)) _ _ _
  rw [diagnostic,len]
  split
  · rename_i empty
    exact Run.yes (l := .halt) (decide_eq_true empty) trivial trivial Run.refl
  · rename_i more
    exact Run.no (decide_eq_false more) trivial trivial (Run.assign trivial (Run.label Run.refl))

theorem empty (pass : s.mem 50005 = 1) (zero : s.mem 50006 = 0) :
    Run B.after_80 s B.halt (counted s 0) [] := header pass zero

private theorem bump (s : St) (n p : Nat) :
    setReg (checking s n p) R.p (p+1) = checking s n (p+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext a
  by_cases eq : a = R.p <;> simp [checking,setReg,HostPort.setReg,eq]

private theorem advance (cap : n ≤ 131072) (inside : p < 3500000+n)
    (nz : (checking s n p).mem p ≠ 0) :
    Run B.check_root (checking s n p) (if p+1 < 3500000+n then B.check_root else B.root_loaded)
      (checking s n (p+1)) [] := by
  have rd : p < 33554432 := by omega
  have inc : p+1 < 2^64 := by omega
  have endPtr : 3500000+n < 2^64 := by omega
  rw [← bump]
  refine Run.no (decide_eq_false nz) ⟨trivial,rd⟩ trivial (Run.assign ⟨trivial,trivial,inc⟩ ?_)
  split
  · rename_i more
    exact Run.yes (l := .check_root) (decide_eq_true more) trivial ⟨trivial,trivial,endPtr⟩ Run.refl
  · rename_i stop
    exact Run.no (decide_eq_false stop) trivial ⟨trivial,trivial,endPtr⟩ Run.refl

private theorem scan (cap : n ≤ 131072) (endPtr : p + src.length = 3500000+n)
    (data : At (counted s n).mem p src) :
    Run (if p < 3500000+n then B.check_root else B.root_loaded) (checking s n p)
      (if 0 ∈ src then B.halt else B.root_loaded) (checking s n (p + src.idxOf 0)) [] := by
  induction src generalizing p with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at endPtr
    rw [ite_eq_right (show ¬ p < 3500000+n by omega)]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    rw [List.length_cons] at endPtr
    have inside : p < 3500000+n := by omega
    rw [ite_eq_left inside]
    by_cases zero : x = 0
    · rw [zero,ite_eq_left (List.mem_cons_self ..),List.idxOf_cons_self,Nat.add_zero]
      have rd : p < 33554432 := by omega
      exact Run.yes (l := .halt) (decide_eq_true (head.trans zero)) ⟨trivial,rd⟩ trivial Run.refl
    · have nz : (checking s n p).mem p ≠ 0 := fun eq => zero (head.symm.trans eq)
      simp only [List.mem_cons,Ne.symm zero,false_or,List.idxOf_cons,beq_iff_eq,zero,ite_false]
      rw [show p + (xs.idxOf 0 + 1) = p+1 + xs.idxOf 0 by omega]
      exact (advance cap inside nz).thenSilent (ih (by omega) tail)

theorem inspect (pass : s.mem 50005 = 1) (actual : s.mem 50006 = src.length)
    (data : At s.mem 3500000 src) (cap : src.length ≤ 131072) (more : src ≠ []) :
    Run B.after_80 s (if 0 ∈ src then B.halt else B.root_loaded)
      (checking s src.length (3500000 + src.idxOf 0)) [] := by
  have pos := List.length_pos_iff.mpr more
  have start := header pass actual
  rw [ite_eq_right (Nat.ne_of_gt pos),ite_eq_right (Nat.ne_of_gt pos)] at start
  have loop := scan (s := s) (p := 3500000) (src := src) cap rfl
    (At_upd_out data (.inl (by decide)))
  rw [ite_eq_left (show 3500000 < 3500000 + src.length by omega)] at loop
  exact start.thenSilent loop

theorem nul (pass : s.mem 50005 = 1) (actual : s.mem 50006 = src.length)
    (data : At s.mem 3500000 src) (cap : src.length ≤ 131072) (bad : 0 ∈ src) :
    Run B.after_80 s B.halt (checking s src.length (3500000 + src.idxOf 0)) [] := by
  have more : src ≠ [] := fun eq => List.not_mem_nil (eq ▸ bad)
  simpa only [ite_eq_left bad] using inspect pass actual data cap more

theorem validate (input : Input path r src s) :
    Run B.after_80 s B.root_loaded (checking s src.length (3500000 + src.length)) [] := by
  simpa only [ite_eq_right input.clean,List.idxOf_eq_length input.clean] using
    inspect input.pass input.actual input.data input.cap input.nonempty

def Failed (m : HostPath.Memory) : Prop :=
  m 50005 ≠ 1 ∨ m 50006 = 0 ∨ 0 ∈ HostPath.cells m 3500000 (m 50006)

def haltState (s : St) :=
  if s.mem 50005 ≠ 1 then store s 75 64
  else if s.mem 50006 = 0 then counted s 0
  else checking s (s.mem 50006) (3500000 + (HostPath.cells s.mem 3500000 (s.mem 50006)).idxOf 0)

/-- No valid name, path separation, or assumed upper bound on body words
is needed for any rejection. `cap` follows from the actual slot 20 run. -/
theorem reject (cap : s.mem 50006 ≤ 131072) (bad : Failed s.mem) :
    Run B.after_80 s B.halt (haltState s) [] := by
  unfold haltState
  split
  · exact failed ‹_›
  · rename_i hit
    have pass := Decidable.of_not_not hit
    split
    · exact empty pass ‹_›
    · rename_i nz
      have found := (bad.resolve_left hit).resolve_left nz
      have len := HostedFile.cells_length s.mem 3500000 (s.mem 50006)
      have halt := nul pass len.symm ProofDriver.read_at (len.symm ▸ cap) found
      rw [len] at halt
      exact halt

end FormLang.Stage2.HostedCompile.RootCopy
