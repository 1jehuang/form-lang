import FormLang.Stage2.HostedCompileSiblingNameCopy

/-! Terminate the new record name, then copy the literal from `[1013]`.
The bottom test rereads `[p - 1]` after both increments and after the
store. The literal's NUL also goes into the pathname. The next two
branches take the minimum with the remaining budget and per-file cap. -/
namespace FormLang.Stage2.HostedCompile.SiblingName
open SelfHost SelfHost.Stage1
open Artifact (codes)
open ProofInbox (Path Root cursor data suffix guards_iff identifier_bytes)
open ProofDriver (RAM write write_out)
open ProofJobs (Cells)
open ProofImports (File)

variable {s : St} {m : RAM} {p dst : Nat} {xs : Cells} {q : Path} {r : Root}
  {fs : List File} {name : Cells}

def entered (s : St) (r : Root) (fs : List File) (name : Cells) : St :=
  let u := identified s r fs name
  let t := store u (u.regs R.free) 0
  let t := setReg (setReg t R.free (u.regs R.free+1)) R.start (u.regs R.start+1)
  setReg t R.p (t.mem 1013)

theorem free_low (fs : List File) : 400000 ≤ (cursor fs).free := Nat.le_add_right _ _

theorem Input.room (h : Input s q r fs name) : data (cursor fs) name < 2497152 - 1 :=
  (guards_iff.mp h.guards).2.2.2

private theorem terminate (h : Input s q r fs name) :
    Run B.extension (identified s r fs name) B.append_ext (entered s r fs name) [] := by
  have count := List.length_pos_iff.mpr (identifier_bytes h.request.id).1
  have nonempty : s.regs R.start + name.length ≠ s.regs R.start := by omega
  have lo := free_low fs
  have room := h.room
  unfold data at room
  have off : (cursor fs).free + name.length ≠ 9999 := by omega
  have wr : (cursor fs).free + name.length < 33554432 := by omega
  have incF : (cursor fs).free + name.length + 1 < 2^64 := by omega
  have := h.end_le
  have := h.high
  have incA : s.regs R.start + name.length + 1 < 2^64 := by omega
  refine Run.no (decide_eq_false nonempty) trivial trivial ?_
  refine Run.store off trivial trivial wr ?_
  refine Run.assign ⟨trivial,trivial,incF⟩ (Run.assign ⟨trivial,trivial,incA⟩ ?_)
  exact Run.assign ⟨trivial,show 1013 < 33554432 by decide⟩ (Run.label Run.refl)

theorem entered_frame (h : Input s q r fs name) (i : Nat) (diag : i ≠ 75)
    (path : i < 200000 ∨ 204096 ≤ i) (record : i < (cursor fs).free ∨ data (cursor fs) name ≤ i) :
    (entered s r fs name).mem i = s.mem i := by
  change Isa.upd (write (write (write (Isa.upd s.mem 75 26) 200000 (codes r.dir))
    (200000 + r.dir.length) name) (cursor fs).free name) ((cursor fs).free + name.length) 0 i = _
  have size := h.short
  have len : (codes r.dir).length = r.dir.length := List.length_map _
  unfold data at record
  rw [Isa.upd,ite_eq_right (by omega),write_out (by omega),write_out (by omega),
    write_out (by omega),Isa.upd,ite_eq_right diag]

private theorem literal (h : Input s q r fs name) :
    At (entered s r fs name).mem (s.mem 1013) (codes suffix ++ [0]) := by
  apply At_frame (through_at.mp h.literal.words).2
  intro i lo hi
  rw [List.length_append,List.length_singleton,codes,List.length_map] at hi
  have low := h.literal.low
  have path := h.literalApart.path
  have records := h.literalApart.records
  have free := free_low fs
  have room := h.room
  exact entered_frame h i (by omega) (by omega) (by omega)

/-- Fall-through of the post-test at line 186, before the diagnostic. -/
def afterLiteral := B.append_ext.drop 4

private theorem literalStep (s : St) (m : RAM) (hi : p < 10000000) (lo : 200000 ≤ dst)
    (room : dst < 204096) (apart : p < 200000 ∨ 204096 ≤ p) :
    Run B.append_ext (moving s m p dst) (if m p ≠ 0 then B.append_ext else afterLiteral)
      (moving s (Isa.upd m dst (m p)) (p+1) (dst+1)) [] := by
  have rd : p < 33554432 := by omega
  have off : dst ≠ 9999 := by omega
  have wr : dst < 33554432 := by omega
  have inc : p+1 < 2^64 := by omega
  have bump : dst+1 < 2^64 := by omega
  have back : p+1-1 < 33554432 := by omega
  have reread : Isa.upd m dst (m p) (p+1-1) = m p := by
    rw [Nat.add_sub_cancel,Isa.upd,ite_eq_right (by omega)]
  refine Run.store off trivial ⟨trivial,rd⟩ wr ?_
  refine Run.assign ⟨trivial,trivial,bump⟩ (Run.assign ⟨trivial,trivial,inc⟩ ?_)
  change Run _ (setReg (setReg (moving s (Isa.upd m dst (m p)) p dst) R.q (dst+1)) R.p (p+1)) _ _ _
  rw [moving_q,moving_p]
  split
  · rename_i nz
    exact Run.yes (l := .append_ext) (decide_eq_true (show Isa.upd m dst (m p) (p+1-1) ≠ 0
      by rw [reread]; exact nz)) ⟨⟨trivial,trivial⟩,back⟩ trivial Run.refl
  · rename_i zero
    exact Run.no (decide_eq_false (show ¬ Isa.upd m dst (m p) (p+1-1) ≠ 0
      by rw [reread]; exact zero)) ⟨⟨trivial,trivial⟩,back⟩ trivial Run.refl

private theorem append (s : St) (words : At m p (xs ++ [0])) (clean : 0 ∉ xs)
    (hi : p + xs.length < 10000000) (apart : p + xs.length < 200000 ∨ 204096 ≤ p)
    (lo : 200000 ≤ dst) (room : dst + xs.length < 204096) :
    Run B.append_ext (moving s m p dst) afterLiteral
      (moving s (write m dst (xs ++ [0])) (p + xs.length + 1) (dst + xs.length + 1)) [] := by
  induction xs generalizing p dst m with
  | nil =>
    have last := literalStep s m (p := p) hi lo room apart
    rw [(At_cons.mp words).1,ite_eq_right (by decide)] at last
    exact last
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp words
    rw [List.mem_cons,not_or] at clean
    rw [List.length_cons] at hi apart room ⊢
    have first := literalStep s m (show p < 10000000 by omega) lo (by omega) (by omega)
    rw [head,ite_eq_left (Ne.symm clean.1)] at first
    apply Run.silentThen first
    rw [List.cons_append,write,show p+(xs.length+1) = p+1+xs.length by omega,
      show dst+(xs.length+1) = dst+1+xs.length by omega]
    have sep : dst < p+1 ∨ p+1+(xs ++ [0]).length ≤ dst := by
      rw [List.length_append,List.length_singleton]; omega
    exact ih (At_upd_out tail sep) clean.2 (by omega) (by omega) (by omega) (by omega)

def suffixed (s : St) (r : Root) (fs : List File) (name : Cells) : St :=
  let t := entered s r fs name
  moving t (write t.mem (t.regs R.q) (codes suffix ++ [0]))
    (t.regs R.p + suffix.length + 1) (t.regs R.q + suffix.length + 1)

theorem appendLiteral (h : Input s q r fs name) :
    Run B.request s afterLiteral (suffixed s r fs name) [] := by
  let t := entered s r fs name
  have p : t.regs R.p = s.mem 1013 := entered_frame h 1013 (by decide)
    (.inl (by decide)) (.inl (by have := free_low fs; omega))
  have dst : t.regs R.q = 200000 + r.dir.length + name.length := rfl
  have len : (codes suffix).length = suffix.length := List.length_map _
  have size := h.short
  have copy := append t (literal h) (by decide)
    (by rw [len]; exact h.literal.high) (by rw [len]; exact h.literalApart.path)
    (show 200000 ≤ t.regs R.q by omega) (by omega)
  rw [← p,moving_self,len] at copy
  exact (identify h).thenSilent ((terminate h).thenSilent copy)

private theorem overwrite (s : St) (a b : Nat) :
    setReg (setReg s R.limit a) R.limit b = setReg s R.limit b := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases eq : i = R.limit <;> simp [setReg,HostPort.setReg,eq]

private theorem reserve (s : St) (left : s.regs R.left ≠ 0)
    (room : s.regs R.free < s.regs R.bound - 1) :
    Run afterLiteral s B.read_next (setReg (store s 75 22) R.limit
      (min (s.regs R.bound - 2 - s.regs R.free) (s.regs R.left))) [] := by
  refine Run.slot (Run.no (decide_eq_false left) trivial trivial ?_)
  refine Run.no (decide_eq_false (Nat.not_le.mpr room)) trivial ⟨trivial,trivial⟩ ?_
  refine Run.assign ⟨⟨trivial,trivial⟩,trivial⟩ ?_
  by_cases enough : s.regs R.left ≥ s.regs R.bound - 2 - s.regs R.free
  · rw [Nat.min_eq_left enough]
    exact Run.yes (l := .read_next) (decide_eq_true enough) trivial trivial Run.refl
  · rw [Nat.min_eq_right (Nat.le_of_not_ge enough)]
    refine Run.no (decide_eq_false enough) trivial trivial (Run.assign trivial (Run.label ?_))
    change Run B.read_next (setReg (setReg (store s 75 22) R.limit
      (s.regs R.bound - 2 - s.regs R.free)) R.limit (s.regs R.left)) _ _ _
    rw [overwrite]
    exact Run.refl

private theorem cap (s : St) (n : Nat) :
    Run B.read_next (setReg s R.limit n) B.bounded (setReg s R.limit (min n 131072)) [] := by
  by_cases small : n ≤ 131072
  · rw [Nat.min_eq_left small]
    exact Run.yes (l := .bounded) (decide_eq_true small) trivial trivial Run.refl
  · rw [Nat.min_eq_right (Nat.le_of_not_ge small)]
    refine Run.no (decide_eq_false small) trivial trivial (Run.assign trivial (Run.label ?_))
    change Run B.bounded (setReg (setReg s R.limit n) R.limit 131072) _ _ _
    rw [overwrite]
    exact Run.refl

/-- The `free` used to compute the limit is one past the NUL just stored.
Equality in either comparison skips the corresponding assignment. -/
theorem bounded (h : Input s q r fs name) :
    Run B.request s B.bounded (setReg (store (suffixed s r fs name) 75 22) R.limit
      (ProofInbox.limit (cursor fs) name)) [] := by
  let t := suffixed s r fs name
  have free : t.regs R.free = data (cursor fs) name := rfl
  have left : t.regs R.left = (cursor fs).left := h.left
  have bound : t.regs R.bound = 2497152 := h.bound
  have pick := reserve t (by rw [left]; exact (guards_iff.mp h.guards).2.2.1)
    (by rw [free,bound]; exact h.room)
  rw [bound,free,left] at pick
  exact (appendLiteral h).thenSilent (pick.thenSilent (cap _ _))

end FormLang.Stage2.HostedCompile.SiblingName
