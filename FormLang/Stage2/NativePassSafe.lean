import FormLang.Stage2.NativePassProof
import FormLang.Stage2.SafeLink
import FormLang.Stage2.SysReloc

/-! Memory and addition bounds for the first pass, before lowering its far loop. -/
namespace FormLang.Stage2.NativePass
open Isa SelfHost SelfHost.Stage1 NativeRuntime NativeCompiler Backend.Rv64 SafeLink

def LiteralSafe : Prop := ∀ s : MSt, s.regs 4 ≤ 26 → s.regs 5 < 2^64 →
  s.regs 2 + 8 ≤ Resource.memoryEnd → 0x1200 ≤ s.regs 2 → ∃ t, Run (Sys.gen NativeLiteral.emit) s t

def BasicSafe : Prop := ∀ b : Basic, Supported (.basic b) → ∀ s : MSt, Ready (.basic b) s →
  s.regs 2 + (chunks (.basic b)).length ≤ Resource.memoryEnd → 0x1200 ≤ s.regs 2 →
  Run dispatchStmt s (brun dispatchStmt s)

def ReadSafe : Prop := ∀ s : MSt, s.regs 1 + 4 ≤ Resource.memoryEnd → 0x1200 ≤ s.regs 1 →
  Run readStmt s (brun readStmt s)

private theorem inc_safe {p : Nat} (h : p < Resource.memoryEnd) : p + 1 < W :=
  Nat.lt_of_le_of_lt h (by decide : Resource.memoryEnd < W)

private theorem basic_safe (basic : BasicSafe) (b : Basic) (s : MSt)
    (hr : Ready (.basic b) s) (ok : Supported (.basic b)) (room : s.regs 2 + 8 ≤ Resource.memoryEnd)
    (base : 0x1200 ≤ s.regs 2) (lo : s.regs 3 ≠ 0) (hi : s.regs 3 < 6) :
    ∃ t, Run (select (Sys.gen NativeLiteral.emit)) s t := by
  let v := execB (.sub 8 9 3) (execB (.li 9 6) s)
  have size : (chunks (.basic b)).length ≤ 8 := by cases b <;> simp only [chunks] <;> decide
  have space : s.regs 2 + (chunks (.basic b)).length ≤ Resource.memoryEnd := by omega
  have nz : v.regs 8 ≠ 0 := Nat.sub_ne_zero_of_lt hi
  exact ⟨_,.ifz_nz lo (.seq (.basic trivial) (.seq (.basic trivial)
    (.ifz_nz nz (basic b ok v hr space base))))⟩

private theorem reserve_safe (s : MSt) (room : s.regs 2 + 8 ≤ Resource.memoryEnd)
    (lo : 6 ≤ s.regs 3) (hi : s.regs 3 < 8) :
    ∃ t, Run (select (Sys.gen NativeLiteral.emit)) s t := by
  have z : 6 - s.regs 3 = 0 := Nat.sub_eq_zero_of_le lo
  have nz : 8 - s.regs 3 ≠ 0 := Nat.sub_ne_zero_of_lt hi
  have inc := inc_safe (p := s.regs 2) (by omega)
  unfold select boundedStmt
  exact ⟨_,.ifz_nz (by omega) (.seq (.basic trivial) (.seq (.basic trivial) (.ifz_z z
    (.seq (.basic trivial) (.seq (.basic trivial) (.ifz_nz nz (.seq (.basic trivial) (.basic inc))))))))⟩

private theorem select_safe (lit : LiteralSafe) (basic : BasicSafe) (i : Instr) (ok : Admitted i)
    (s : MSt) (hr : Ready i s) (room : s.regs 2 + 8 ≤ Resource.memoryEnd) (base : 0x1200 ≤ s.regs 2) :
    ∃ t, Run (select (Sys.gen NativeLiteral.emit)) s t := by
  cases i with
  | basic b =>
    cases b with
    | li d n =>
      obtain ⟨op,a,b,c⟩ := hr
      have hd : s.regs 4 ≤ 26 := Nat.le_trans (Nat.le_of_eq a) ok.1
      have hn : s.regs 5 < 2^64 := by rw [b]; exact ok.2
      let v := execB (.sub 8 9 4) (execB (.li 9 27) s)
      obtain ⟨t,run⟩ := lit v hd hn room base
      have nz : v.regs 8 ≠ 0 := Nat.sub_ne_zero_of_lt (show s.regs 4 < 27 by omega)
      exact ⟨t,.ifz_z op (.seq (.basic trivial) (.seq (.basic trivial) (.ifz_nz nz (.ifz_z c run))))⟩
    | ldw | stw => contradiction
    | _ => apply basic_safe basic _ s hr ok room base <;> simp [hr.1, encode]
  | bz | jmp => apply reserve_safe s room <;> simp [hr.1, encode]

/-- Safety of one admitted record, also usable before a later rejecting record. -/
theorem body_safe (lit : LiteralSafe) (basic : BasicSafe) (read : ReadSafe)
    (i : Instr) (ok : Admitted i) (s : MSt)
    (h : HasRecord i (upd s.mem (s.regs 26) (s.regs 2)) (s.regs 1))
    (src : 0x1200 ≤ s.regs 1 ∧ s.regs 1 + 4 ≤ Resource.memoryEnd)
    (dst : 0x1200 ≤ s.regs 2 ∧ s.regs 2 + 8 ≤ Resource.memoryEnd)
    (tbl : 0x1200 ≤ s.regs 26 ∧ s.regs 26 < Resource.memoryEnd) : ∃ t, Run body s t := by
  let v := execB (.add 26 26 9) (execB (.li 9 1) (execB (.st 26 2) s))
  obtain ⟨_,run⟩ := select_safe lit basic i ok _ (read_run i v h).1 dst.2 dst.1
  exact ⟨_,.seq (.basic tbl) (.seq (.basic trivial) (.seq (.basic (inc_safe tbl.2))
    (.seq (read v src.2 src.1) (.seq run (.seq (.basic trivial) (.basic trivial))))))⟩

private theorem terminal_safe (s : MSt) (flag : s.regs 12 = 0)
    (tbl : 0x1200 ≤ s.regs 26 ∧ s.regs 26 < Resource.memoryEnd)
    (dst : 0x1200 ≤ s.regs 2 ∧ s.regs 2 < Resource.memoryEnd) : ∃ t, Run finish s t := by
  exact ⟨_,.ifz_z flag (.seq (.basic tbl) (.seq
    (.seq (.seq (.seq (.basic trivial) .skip)
      (.seq (.basic dst) (.seq (.basic trivial) (.basic (inc_safe dst.2))))) .skip)
    (.seq (.basic trivial) (.basic trivial))))⟩

/-- Budget eight slots per remaining record and one for the final ECALL.
The source cursor bounds both the table and the output cursor from below. -/
private theorem traverse_safe (lit : LiteralSafe) (basic : BasicSafe) (read : ReadSafe)
    (C : List Instr) (ok : ∀ i ∈ C, Admitted i) (s : MSt)
    (input : At s.mem (s.regs 1) (assemble C)) (count : s.regs 10 = 4*C.length)
    (flag : s.regs 12 = 0) (sep : s.regs 1 + 4*C.length ≤ s.regs 26)
    (space : s.regs 26 + C.length < s.regs 2)
    (room : s.regs 2 + 8*C.length < Resource.memoryEnd) (base : 0x1200 ≤ s.regs 1) :
    ∃ t, Run (.seq (.whilenz 10 body) finish) s t := by
  induction C generalizing s with
  | nil =>
    obtain ⟨t,exit⟩ := terminal_safe s flag (by omega) (by omega)
    exact ⟨t,.seq (.w_z count) exit⟩
  | cons i is ih =>
    rw [List.length_cons] at count sep space room
    have h := At_upd_out (v := s.regs 2) (k := s.regs 26) input
      (.inr (by rw [assemble_length,List.length_cons]; omega))
    change At _ _ (encode i ++ assemble is) at h
    obtain ⟨head,tail⟩ := At_append.mp h
    rw [encode_length] at tail
    obtain ⟨v,run⟩ := body_safe lit basic read i (ok i (.head _)) s (has_record head)
      (by omega) (by omega) (by omega)
    obtain ⟨u,_,eval,m,q,p,x,n,f⟩ := body_run_pass NativeLiteral.emit_run i (ok i (.head _)) s
      (has_record head)
    obtain ⟨_,e⟩ := run.eval
    obtain rfl := (e.det eval).1
    have rest : At v.mem (v.regs 1) (assemble is) := by
      rw [m,q]
      apply At_frame tail
      intro k _ hi
      rw [assemble_length] at hi
      exact writeWords_frame _ _ _ _ (.inl (by omega))
    have := SysReloc.width_bound i
    obtain ⟨t,both⟩ := ih (fun j hj => ok j (.tail _ hj)) v rest (by omega)
      (f.trans flag) (by omega) (by omega) (by omega) (by omega)
    cases both with
    | seq loop exit => exact ⟨t,.seq (.w_nz (by omega) run loop) exit⟩

private theorem setup_safe (OUT payload table maxRecords : Nat) (s : MSt) (lp : Stmt)
    (src : 0x1200 ≤ OUT-1 ∧ OUT-1 < Resource.memoryEnd)
    (fits : s.mem (OUT-1) - OUT ≤ 4*maxRecords)
    (go : ∀ v : MSt, v.mem = s.mem → v.regs 1 = OUT → v.regs 2 = payload →
      v.regs 26 = table → v.regs 10 = s.mem (OUT-1) - OUT → v.regs 12 = 0 →
      ∃ t, Run (.seq lp finish) v t) : ∃ t, Run (wrapAt OUT payload table maxRecords lp) s t := by
  have step {b : Basic} {a : Stmt} {v : MSt} (safe : SafeAt Resource.memoryEnd (.basic b) v)
      (rest : ∃ t, Run a (execB b v) t) : ∃ t, Run (.seq (.basic b) a) v t := by
    obtain ⟨t,run⟩ := rest
    exact ⟨t,.seq (.basic safe) run⟩
  have enter {v : MSt} (m : v.mem = s.mem) (q : v.regs 1 = OUT) (p : v.regs 2 = payload)
      (x : v.regs 26 = table) (n : v.regs 10 = s.mem (OUT-1) - OUT) (f : v.regs 12 = 0)
      (z : v.regs 8 = s.mem (OUT-1) - OUT - 4*maxRecords) :
      ∃ t, Run (.ifz 8 (.seq lp finish) rejectStmt) v t := by
    obtain ⟨t,run⟩ := go v m q p x n f
    exact ⟨t,.ifz_z (z.trans (Nat.sub_eq_zero_of_le fits)) run⟩
  unfold wrapAt
  iterate 5 (apply step; exact trivial)
  apply step
  · exact src
  iterate 3 (apply step; exact trivial)
  apply enter <;> rfl

/-- First-pass safety on exactly the inputs of `pass_correct`, using the ordinary
loop before the trampoline transformation. -/
theorem pass_safe (lit : LiteralSafe) (basic : BasicSafe) (read : ReadSafe)
    (C : List Instr) (ok : ∀ i ∈ C, Admitted i) (fits : C.length ≤ maxRecords)
    (s : MSt) (input : At s.mem OUT (assemble C)) (len : s.mem (OUT-1) = OUT + 4*C.length) :
    ∃ t, Run (wrap (.whilenz 10 body)) s t := by
  have src : 0x1200 ≤ OUT-1 ∧ OUT-1 < Resource.memoryEnd := by decide
  apply setup_safe OUT payload table maxRecords s _ src (by omega)
  intro v m q p x n flag
  have sep := layout.1
  have space : table + maxRecords < payload := by decide
  have room : payload + 8 * maxRecords + 1 ≤ Resource.memoryEnd := layout.2.2
  exact traverse_safe lit basic read C ok v (by rw [m,q]; exact input)
    (by omega) flag (by omega) (by omega) (by omega) (by omega)

end FormLang.Stage2.NativePass
