import FormLang.Stage2.HostedCompileSiblingFileRead

/-! The three stops after `compile.form` dispatches a sibling. The file's
pass bit is checked before its length. A successful transfer can still
leave an empty or NUL-containing source. In the latter case the scan
stops at the first NUL, without touching a later byte or appending a NUL. -/
namespace FormLang.Stage2.HostedCompile.SiblingFile
open SelfHost SelfHost.Stage1
open ProofInbox (Path Directory observations source)
open ProofInbox.Metadata (Inputs)
open ProofJobs (Cells)
open HostedFile.Ingress (Result)

variable {s : St} {src : Cells} {e : Inputs} {world : Directory} {q : Path} {d n : Nat}

private theorem scanBad (words : At s.mem (s.regs R.p) src) (bad : 0 ∈ src)
    (endPtr : s.regs R.p + src.length = s.regs R.free) (room : s.regs R.free < 2497152) :
    ∃ t, Run B.check_import s B.halt t [] ∧ t.mem = s.mem ∧
      t.regs R.p = s.regs R.p + src.idxOf 0 := by
  induction src generalizing s with
  | nil => cases bad
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp words
    rw [List.length_cons] at endPtr
    have rd : s.regs R.p < 33554432 := by omega
    by_cases zero : x = 0
    · exact ⟨s,Run.yes (l := .halt) (decide_eq_true (head.trans zero)) ⟨trivial,rd⟩ trivial Run.refl,
        rfl,by rw [zero,List.idxOf_cons_self,Nat.add_zero]⟩
    have rest := (List.mem_cons.mp bad).resolve_left (Ne.symm zero)
    have pos := List.length_pos_of_mem rest
    have inc : s.regs R.p + 1 < 2^64 := by omega
    have more : s.regs R.p + 1 < s.regs R.free := by omega
    let u := setReg s R.p (s.regs R.p + 1)
    have next : Run B.check_import s B.check_import u [] :=
      Run.no (decide_eq_false (fun eq => zero (head.symm.trans eq))) ⟨trivial,rd⟩ trivial
        (Run.assign ⟨trivial,trivial,inc⟩ (Run.yes (l := .check_import)
          (decide_eq_true more) trivial trivial Run.refl))
    have end' : s.regs R.p + 1 + xs.length = s.regs R.free := by omega
    obtain ⟨t,path,kept,p⟩ := ih (s := u) tail rest end' room
    refine ⟨t,next.thenSilent path,kept,?_⟩
    change t.regs R.p = s.regs R.p + 1 + xs.idxOf 0 at p
    simp only [p,List.idxOf_cons,beq_iff_eq,zero,ite_false]
    omega

private theorem overwrite (s : St) : store (store s 75 27) 75 22 = store s 75 22 := by
  refine NamedScalar.State.ext rfl ?_
  funext i
  by_cases eq : i = 75 <;> simp [store,HostPort.store,Isa.upd,eq]

private theorem invalid (pass : s.mem 50005 = 1) (low : 400000 ≤ s.regs R.free)
    (room : s.regs R.free + s.mem 50006 < 2497152)
    (bad : s.mem 50006 = 0 ∨ 0 ∈ HostPath.cells s.mem (s.regs R.free) (s.mem 50006)) :
    ∃ t, Run B.after_202 s B.halt t [] ∧ t.mem = Isa.upd s.mem 75 22 := by
  let n := s.mem 50006
  let u := setReg (store s 75 22) R.n n
  suffices done : ∃ t, Run (B.after_202.drop 4) u B.halt t [] ∧ t.mem = u.mem by
    obtain ⟨t,tail,kept⟩ := done
    refine ⟨t,Run.slot (Run.no (decide_eq_false (fun ne => ne pass))
      ⟨trivial,show 50005 < 33554432 by decide⟩ trivial ?_),kept⟩
    refine Run.slot (Run.assign ⟨trivial,show 50006 < 33554432 by decide⟩ ?_)
    change Run _ (setReg (store (store s 75 27) 75 22) R.n n) _ _ _
    rw [overwrite]; exact tail
  by_cases empty : n = 0
  · exact ⟨u,Run.yes (l := .halt) (decide_eq_true empty) trivial trivial Run.refl,rfl⟩
  let v := setReg (setReg (setReg u R.left (s.regs R.left - n)) R.p (s.regs R.free))
    R.free (s.regs R.free + n)
  have add : s.regs R.free + n < 2^64 := Nat.lt_trans room (by decide)
  have start : Run (B.after_202.drop 4) u B.check_import v [] :=
    Run.no (decide_eq_false empty) trivial trivial (Run.assign ⟨trivial,trivial⟩
      (Run.assign trivial (Run.assign ⟨trivial,trivial,add⟩ (Run.label Run.refl))))
  have words : At v.mem (v.regs R.p) (HostPath.cells s.mem (s.regs R.free) n) :=
    At_upd_out ProofDriver.read_at (.inl (show 75 < s.regs R.free by omega))
  have endPtr := congrArg (s.regs R.free + ·) (HostedFile.cells_length s.mem (s.regs R.free) n)
  obtain ⟨t,path,kept,_⟩ := scanBad words (bad.resolve_left empty) endPtr room
  exact ⟨t,start.thenSilent path,kept⟩

private theorem returnedSize {m : ProofDriver.RAM} (result : Result e world q d n m)
    (pass : m 50005 = 1) : m 50006 ≤ n := by
  have eq := result.received
  rw [ite_eq_left pass] at eq
  obtain ⟨o,_,ok⟩ := Option.bind_eq_some_iff.mp eq.symm
  obtain ⟨_,size,cap,_,_,packed⟩ := HostFile.read_exact ok
  rw [HostPacking.pack_length packed,Nat.one_mul,HostedFile.cells_length] at size
  exact size.symm ▸ cap

/-- The diagnostic is a function of the actual returned pass bit. The
count bound required by the scan is derived even for rejected bytes. -/
theorem reject (result : Result e world q (s.regs R.free) n s.mem)
    (low : 400000 ≤ s.regs R.free) (room : s.regs R.free + n < 2497152)
    (bad : source (observations e.env) q (s.regs R.free) n = none) :
    ∃ t, Run B.after_202 s B.halt t [] ∧
      t.mem = Isa.upd s.mem 75 (if s.mem 50005 = 1 then 22 else 27) := by
  by_cases pass : s.mem 50005 = 1
  · rw [ite_eq_left pass]
    have size := returnedSize result pass
    apply invalid pass low (by omega)
    rw [result.source,ite_eq_left pass] at bad
    split at bad <;> first | assumption | contradiction
  · rw [ite_eq_right pass]
    exact ⟨store s 75 27,Run.slot (Run.yes (l := .halt) (decide_eq_true pass)
      ⟨trivial,show 50005 < 33554432 by decide⟩ trivial Run.refl),rfl⟩

end FormLang.Stage2.HostedCompile.SiblingFile
