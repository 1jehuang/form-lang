import FormLang.Stage2.NativeFailureSafe
import FormLang.Stage2.NativeBasicSafe
import FormLang.Stage2.NativeLiteralSafe
import FormLang.Stage2.NativePassSafe

/-! Rejection in the first native pass on assembled Form instructions. The
prefix may already have emitted words and the rejecting iteration itself
stores a table entry. Neither may modify the publication gap. -/
namespace FormLang.Stage2.NativePass
open Isa SelfHost SelfHost.Stage1 NativeRuntime NativeCompiler Backend.Rv64 SafeLink

private def Rejects (code : Stmt) (s : MSt) : Prop :=
  ∃ t, Run code s t ∧ t.mem = s.mem ∧ t.regs 10 = 0 ∧ t.regs 12 = 1

/-- The continuation is required only if the register check passes. -/
private theorem reject_bound {s : MSt} {r lim : Nat} {yes : Stmt} (hr : r ≠ 9)
    (go : s.regs r ≤ lim → Rejects yes (execB (.sub 8 9 r) (execB (.li 9 (lim+1)) s))) :
    Rejects (boundedStmt r lim yes) s := by
  let v := execB (.sub 8 9 r) (execB (.li 9 (lim+1)) s)
  have test : v.regs 8 = lim + 1 - s.regs r := by simp [v,execB,hr]
  by_cases ok : s.regs r ≤ lim
  · obtain ⟨t,run,m,n,f⟩ := go ok
    have nz : v.regs 8 ≠ 0 := by omega
    exact ⟨t,.seq (.basic trivial) (.seq (.basic trivial) (.ifz_nz nz run)),m,n,f⟩
  · have z : v.regs 8 = 0 := by omega
    exact ⟨_,.seq (.basic trivial) (.seq (.basic trivial) (.ifz_z z
      (.seq (.basic trivial) (.basic trivial)))),rfl,rfl,rfl⟩

private theorem reject_three {s : MSt} {cs : List Chunk}
    (bad : ¬(s.regs 4 ≤ 26 ∧ s.regs 5 ≤ 26 ∧ s.regs 6 ≤ 26)) : Rejects (threeStmt cs) s := by
  apply reject_bound (by decide)
  intro d
  apply reject_bound (by decide)
  intro a
  apply reject_bound (by decide)
  intro b
  exact (bad ⟨d,a,b⟩).elim

private theorem reject_two {s : MSt} {cs : List Chunk}
    (bad : ¬(s.regs 4 ≤ 26 ∧ s.regs 5 ≤ 26)) : Rejects (twoStmt cs) s := by
  apply reject_bound (by decide)
  intro d
  apply reject_bound (by decide)
  intro a
  exact (bad ⟨d,a⟩).elim

private theorem take_tag {s : MSt} {yes no : Stmt} (z : s.regs 3 - s.regs 9 = 0)
    (go : Rejects yes (execB (.sub 3 3 9) s)) :
    Rejects (.seq (.basic (.sub 3 3 9)) (.ifz 3 yes no)) s := by
  obtain ⟨t,run,m,n,f⟩ := go
  exact ⟨t,.seq (.basic trivial) (.ifz_z z run),m,n,f⟩

private theorem skip_tag {s : MSt} {yes no : Stmt} (nz : s.regs 3 - s.regs 9 ≠ 0)
    (go : Rejects no (execB (.sub 3 3 9) s)) :
    Rejects (.seq (.basic (.sub 3 3 9)) (.ifz 3 yes no)) s := by
  obtain ⟨t,run,m,n,f⟩ := go
  exact ⟨t,.seq (.basic trivial) (.ifz_nz nz run),m,n,f⟩

/-- For tags 1 and 2 all three fields are registers. For tags 3 and 4 the
third field is padding and only the first two bounds are needed. -/
private theorem reject_registers (s : MSt) (lo : s.regs 3 ≠ 0) (hi : s.regs 3 ≤ 4)
    (bad : ¬(s.regs 4 ≤ 26 ∧ s.regs 5 ≤ 26 ∧ (s.regs 6 ≤ 26 ∨ 3 ≤ s.regs 3))) :
    Rejects dispatchStmt s := by
  have three : ¬(s.regs 4 ≤ 26 ∧ s.regs 5 ≤ 26 ∧ s.regs 6 ≤ 26) :=
    fun h => bad ⟨h.1,h.2.1,.inl h.2.2⟩
  have start {yes code : Stmt} (go : Rejects code (execB (.li 9 1) s)) :
      Rejects (.ifz 3 yes (.seq (.basic (.li 9 1)) code)) s := by
    obtain ⟨t,run,m,n,f⟩ := go
    exact ⟨t,.ifz_nz lo (.seq (.basic trivial) run),m,n,f⟩
  unfold dispatchStmt
  apply start
  by_cases one : s.regs 3 = 1
  · apply take_tag (show s.regs 3 - 1 = 0 by omega)
    exact reject_three three
  apply skip_tag (show s.regs 3 - 1 ≠ 0 by omega)
  by_cases two : s.regs 3 = 2
  · apply take_tag (show s.regs 3 - 1 - 1 = 0 by omega)
    exact reject_three three
  apply skip_tag (show s.regs 3 - 1 - 1 ≠ 0 by omega)
  have pair : ¬(s.regs 4 ≤ 26 ∧ s.regs 5 ≤ 26) := fun h => bad ⟨h.1,h.2,.inr (by omega)⟩
  by_cases ld : s.regs 3 = 3
  · apply take_tag (show s.regs 3 - 1 - 1 - 1 = 0 by omega)
    exact reject_two pair
  apply skip_tag (show s.regs 3 - 1 - 1 - 1 ≠ 0 by omega)
  apply take_tag (show s.regs 3 - 1 - 1 - 1 - 1 = 0 by omega)
  exact reject_two pair

private theorem reject_basic {s : MSt} {lit : Stmt} (lo : s.regs 3 ≠ 0) (hi : s.regs 3 ≤ 4)
    (bad : ¬(s.regs 4 ≤ 26 ∧ s.regs 5 ≤ 26 ∧ (s.regs 6 ≤ 26 ∨ 3 ≤ s.regs 3))) :
    Rejects (select lit) s := by
  let v := execB (.sub 8 9 3) (execB (.li 9 6) s)
  obtain ⟨t,run,m,n,f⟩ := reject_registers v lo hi bad
  have nz : 6 - s.regs 3 ≠ 0 := by omega
  exact ⟨t,.ifz_nz lo (.seq (.basic trivial) (.seq (.basic trivial) (.ifz_nz nz run))),m,n,f⟩

private theorem reject_subword {s : MSt} {lit : Stmt} (op : 8 ≤ s.regs 3) :
    Rejects (select lit) s := by
  have z : 6 - s.regs 3 = 0 := by omega
  have bad : 8 - s.regs 3 = 0 := by omega
  unfold select boundedStmt
  exact ⟨_,.ifz_nz (by omega) (.seq (.basic trivial) (.seq (.basic trivial) (.ifz_z z
    (.seq (.basic trivial) (.seq (.basic trivial) (.ifz_z bad
      (.seq (.basic trivial) (.basic trivial)))))))),rfl,rfl,rfl⟩

private theorem reject_select (lit : Stmt) (i : Instr) (s : MSt) (ready : Ready i s)
    (small : ∀ w ∈ encode i, w < 2^64) (bad : ¬Admitted i) : Rejects (select lit) s := by
  cases i with
  | bz | jmp => exact (bad trivial).elim
  | basic b =>
    obtain ⟨op,a,b',c⟩ := ready
    cases b with
    | fence => exact (bad trivial).elim
    | li d n =>
      have hn := small n (by simp [encode])
      change s.regs 4 = d at a
      have hd : ¬s.regs 4 ≤ 26 := fun h => bad ⟨a ▸ h,hn⟩
      have z : 27 - s.regs 4 = 0 := by omega
      exact ⟨_,.ifz_z op (.seq (.basic trivial) (.seq (.basic trivial) (.ifz_z z
        (.seq (.basic trivial) (.basic trivial))))),rfl,rfl,rfl⟩
    | ldw | stw => apply reject_subword; simp [op,encode]
    | add | sub | ld | st =>
      simp [Admitted,Supported] at bad
      apply reject_basic <;> simp [op,a,b',c,encode] <;> exact bad

/-- Even the rejecting iteration stores the current cursor in the table.
The final truncated subtraction preserves the zero count set by `reject`. -/
private theorem reject_body (i : Instr) (s : MSt)
    (h : HasRecord i (upd s.mem (s.regs 26) (s.regs 2)) (s.regs 1))
    (small : ∀ w ∈ encode i, w < 2^64) (bad : ¬Admitted i)
    (src : 0x1200 ≤ s.regs 1 ∧ s.regs 1 + 4 ≤ Resource.memoryEnd)
    (tbl : 0x1200 ≤ s.regs 26 ∧ s.regs 26 < Resource.memoryEnd) :
    ∃ t, Run body s t ∧ t.mem = upd s.mem (s.regs 26) (s.regs 2) ∧
      t.regs 10 = 0 ∧ t.regs 12 = 1 := by
  let v := execB (.add 26 26 9) (execB (.li 9 1) (execB (.st 26 2) s))
  have inc : s.regs 26 + 1 < W := Nat.lt_of_le_of_lt tbl.2 (by decide : Resource.memoryEnd < W)
  obtain ⟨t,run,m,n,f⟩ := reject_select (Sys.gen NativeLiteral.emit) i _ (read_run i v h).1 small bad
  exact ⟨_,.seq (.basic tbl) (.seq (.basic trivial) (.seq (.basic inc)
    (.seq (read_safe v src.2 src.1) (.seq run (.seq (.basic trivial) (.basic trivial)))))),
    m,congrArg (· - 4) n,f⟩

/-- The table cursor plus the number of remaining records bounds even the
last table store. The payload cursor advances by at most eight per record. -/
private theorem reject_loop (C : List Instr) (s : MSt)
    (input : At s.mem (s.regs 1) (assemble C)) (count : s.regs 10 = 4*C.length)
    (small : ∀ w ∈ assemble C, w < 2^64) (bad : ¬∀ i ∈ C, Admitted i)
    (base : 0x1200 ≤ s.regs 1) (sep : s.regs 1 + 4*C.length ≤ s.regs 26)
    (tbl : s.regs 26 + C.length ≤ table + maxRecords) (dst : payload ≤ s.regs 2)
    (room : s.regs 2 + 8*C.length ≤ Resource.memoryEnd) :
    ∃ t, Run (.whilenz 10 body) s t ∧ t.regs 12 ≠ 0 ∧ NativeBootstrap.GapFrame s t := by
  have ordered : table + maxRecords < payload := by decide
  induction C generalizing s with
  | nil => exact (bad (by simp)).elim
  | cons i is ih =>
    rw [List.length_cons] at count sep tbl room
    have h := At_upd_out (v := s.regs 2) (k := s.regs 26) input
      (.inr (by rw [assemble_length,List.length_cons]; omega))
    change At _ _ (encode i ++ assemble is) at h
    obtain ⟨head,tail⟩ := At_append.mp h
    rw [encode_length] at tail
    change ∀ w ∈ encode i ++ assemble is, w < 2^64 at small
    have src : 0x1200 ≤ s.regs 1 ∧ s.regs 1 + 4 ≤ Resource.memoryEnd := by omega
    have slot : 0x1200 ≤ s.regs 26 ∧ s.regs 26 < Resource.memoryEnd := by omega
    have keep (a : Nat) (lo : table + maxRecords < a) :
        upd s.mem (s.regs 26) (s.regs 2) a = s.mem a := by
      simp [upd,show a ≠ s.regs 26 by omega]
    by_cases ok : Admitted i
    · obtain ⟨v,run⟩ := body_safe NativeLiteral.emit_safe dispatch_safe read_safe i ok s
        (has_record head) src (by omega) slot
      obtain ⟨u,_,eval,m,q,p,x,n,_⟩ := body_run_pass NativeLiteral.emit_run i ok s (has_record head)
      obtain ⟨_,e⟩ := run.eval
      obtain rfl := (e.det eval).1
      have rest : At v.mem (v.regs 1) (assemble is) := by
        rw [m,q]
        apply At_frame tail
        intro k _ hi
        rw [assemble_length] at hi
        exact writeWords_frame _ _ _ _ (.inl (by omega))
      have width := SysReloc.width_bound i
      obtain ⟨t,loop,nz,frame⟩ := ih v rest (by omega)
        (fun w hw => small w (List.mem_append_right _ hw))
        (fun good => bad (List.forall_mem_cons.mpr ⟨ok,good⟩))
        (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨t,.w_nz (by omega) run loop,nz,?_⟩
      intro a lo hi
      rw [frame a lo hi,m,put,writeWords_frame _ _ _ _ (.inl (Nat.lt_of_lt_of_le hi dst)),keep a lo]
    · obtain ⟨v,run,m,z,f⟩ := reject_body i s (has_record head)
        (fun w hw => small w (List.mem_append_left _ hw)) ok src slot
      refine ⟨v,.w_nz (by omega) run (.w_z z),by omega,?_⟩
      intro a lo _
      rw [m,keep a lo]

private theorem far_exit {b : Stmt} {s t : MSt} (loop : Run (.whilenz 10 b) s t)
    (nz : t.regs 12 ≠ 0) : Block (.seq (tramp b) finish) s t := by
  have far : Replace (.whilenz 10 b) (tramp b) := Replace.far rfl
  have exit : Run finish t t := .ifz_nz nz .skip
  intro C p hc
  exact Block.seq (far loop) exit.block hc

private theorem reject_setup (OUT payload table maxRecords : Nat) {s : MSt} {b : Stmt}
    (src : 0x1200 ≤ OUT-1 ∧ OUT-1 < Resource.memoryEnd) (fits : s.mem (OUT-1) - OUT ≤ 4*maxRecords)
    (go : ∀ v : MSt, v.mem = s.mem → v.regs 1 = OUT → v.regs 2 = payload →
      v.regs 26 = table → v.regs 10 = s.mem (OUT-1) - OUT →
      ∃ t, Run (.whilenz 10 b) v t ∧ t.regs 12 ≠ 0 ∧ NativeBootstrap.GapFrame v t) :
    ∃ t, Block (wrapAt OUT payload table maxRecords (tramp b)) s t ∧ t.regs 12 ≠ 0 ∧
      NativeBootstrap.GapFrame s t := by
  have enter {v : MSt} (m : v.mem = s.mem) (q : v.regs 1 = OUT) (p : v.regs 2 = payload)
      (x : v.regs 26 = table) (n : v.regs 10 = s.mem (OUT-1) - OUT)
      (z : v.regs 8 = s.mem (OUT-1) - OUT - 4*maxRecords) :
      ∃ t, Block (.ifz 8 (.seq (tramp b) finish) rejectStmt) v t ∧ t.regs 12 ≠ 0 ∧
        NativeBootstrap.GapFrame s t := by
    obtain ⟨t,loop,nz,frame⟩ := go v m q p x n
    refine ⟨t,Block.ifz_z (z.trans (Nat.sub_eq_zero_of_le fits)) (far_exit loop nz),nz,?_⟩
    intro a lo hi
    rw [frame a lo hi,m]
  have step {b : Basic} {a : Stmt} {v : MSt} (safe : SafeAt Resource.memoryEnd (.basic b) v)
      (go : ∃ t, Block a (execB b v) t ∧ t.regs 12 ≠ 0 ∧ NativeBootstrap.GapFrame s t) :
      ∃ t, Block (.seq (.basic b) a) v t ∧ t.regs 12 ≠ 0 ∧ NativeBootstrap.GapFrame s t := by
    obtain ⟨t,run,nz,frame⟩ := go
    exact ⟨t,Block.seq (Run.basic safe).block run,nz,frame⟩
  unfold wrapAt
  iterate 5 (apply step; exact trivial)
  apply step
  · exact src
  iterate 3 (apply step; exact trivial)
  apply enter <;> rfl

/-- A non-admitted record stops the installed first pass before the final
table entry and ECALL. The word bound rules out oversized natural literals:
the deployed literal path checks the destination, not the immediate width. -/
theorem pass_reject {C : List Instr} {s : MSt} (fits : C.length ≤ maxRecords)
    (input : At s.mem OUT (assemble C)) (len : s.mem LENW = OUT + (assemble C).length)
    (small : ∀ w ∈ assemble C, w < 2^64) (bad : ¬∀ i ∈ C, Admitted i) :
    ∃ t, Block (Sys.gen (pass NativeLiteral.emit)) s t ∧ t.regs 12 ≠ 0 ∧
      NativeBootstrap.GapFrame s t := by
  rw [assemble_length] at len
  unfold LENW at len
  rw [generated]
  apply reject_setup OUT payload table maxRecords (by decide) (by omega)
  intro v m q p x n
  have base : 0x1200 ≤ OUT := by decide
  have sep := layout.1
  have room : payload + 8*maxRecords + 1 ≤ Resource.memoryEnd := layout.2.2
  exact reject_loop C v (by rw [m,q]; exact input) (by omega) small bad
    (by omega) (by omega) (by omega) (by omega) (by omega)

end FormLang.Stage2.NativePass
