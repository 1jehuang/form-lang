import FormLang.Stage2.HostedCompileEntryInit

/-! The root-path and suffix loops of slot 23. Every inspected word is
read at its actual pointer. The scan accounts for the terminating NUL,
including when the directory contains more than one slash. -/
namespace FormLang.Stage2.HostedCompile.Entry
open HostPath (Through)
open ProofInbox (Path Root suffix)

private theorem overwrite (s : St) (r : Fin 23) (x y : Nat) :
    setReg (setReg s r x) r y = setReg s r y := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases eq : i = r <;> simp [setReg,HostPort.setReg,eq]

private theorem swap {r k : Fin 23} (ne : r ≠ k) (s : St) (x y : Nat) :
    setReg (setReg s r x) k y = setReg (setReg s k y) r x := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases eq : i = r <;> simp [setReg,HostPort.setReg,eq,ne]

private def pos (s : St) (name p ch : Nat) : St :=
  setReg (setReg (setReg s R.name name) R.p p) R.ch ch

private theorem pos_ch (s : St) (n p c v : Nat) :
    setReg (pos s n p c) R.ch v = pos s n p v := overwrite ..

private theorem pos_p (s : St) (n p c v : Nat) :
    setReg (pos s n p c) R.p v = pos s n v c := by
  unfold pos
  rw [swap (show R.ch ≠ R.p by decide), overwrite]

private theorem pos_name (s : St) (n p c v : Nat) :
    setReg (pos s n p c) R.name v = pos s v p c := by
  unfold pos
  rw [swap (show R.ch ≠ R.name by decide), swap (show R.p ≠ R.name by decide), overwrite]

private def lastName : Nat → Nat → Path → Nat
  | n, _, [] => n
  | n, p, b :: bs => lastName (if b = 47 then p+1 else n) (p+1) bs

private theorem append_name (n p : Nat) (xs ys : Path) :
    lastName n p (xs ++ ys) = lastName (lastName n p xs) (p + xs.length) ys := by
  induction xs generalizing n p with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, lastName, ih, lastName, List.length_cons]
    rw [show p + 1 + bs.length = p + (bs.length + 1) by omega]

private theorem no_slash (n p : Nat) (xs : Path) (sep : 47 ∉ xs) : lastName n p xs = n := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at sep
    rw [lastName, ite_eq_right (Ne.symm sep.1), ih _ sep.2]

private theorem name_eq {path : Path} {r : Root} (valid : r.Valid path) (p : Nat) :
    lastName p p path = p + r.dir.length := by
  rw [valid.raw, append_name, no_slash _ _ _ valid.split.2]
  have split : r.dir = [] ∨ ∃ front, r.dir = front ++ [47] := valid.split.1
  rcases split with empty | ⟨front, dir⟩
  · rw [empty]; rfl
  · rw [dir, append_name, lastName, ite_eq_left rfl, lastName, List.length_append,
      List.length_singleton, Nat.add_assoc]

private theorem advance (s : St) (n p c : Nat) (b : UInt8) (value : s.mem p = b.toNat)
    (nz : b ≠ 0) (inside : p < s.regs R.path + 4096) (bound : s.regs R.path < 10000000) :
    Run B.scan (pos s n p c) B.scan (pos s (if b = 47 then p+1 else n) (p+1) b.toNat) [] := by
  have safe : s.regs R.path + 4096 < 2^64 := by omega
  have addr : p < 33554432 := by omega
  have inc : p + 1 < 2^64 := by omega
  have nonzero : s.mem p ≠ 0 := fun z => nz (UInt8.toNat_inj.mp (value.symm.trans z))
  refine Run.no (decide_eq_false (Nat.not_le.mpr inside)) trivial ⟨trivial,trivial,safe⟩ ?_
  refine Run.assign ⟨trivial,addr⟩ (Run.no (decide_eq_false nonzero) trivial trivial ?_)
  refine Run.assign ⟨trivial,trivial,inc⟩ ?_
  change Run B.advance (setReg (setReg (pos s n p c) R.ch (s.mem p)) R.p (p+1)) _ _ _
  rw [value, pos_ch, pos_p]
  by_cases slash : b = 47
  · rw [ite_eq_left slash]
    have eq : b.toNat = 47 := UInt8.toNat_inj.mpr slash
    refine Run.no (decide_eq_false (fun ne => ne eq)) trivial trivial ?_
    refine Run.assign trivial (Run.jump (l := .scan) ?_)
    change Run B.scan (setReg (pos s n (p+1) b.toNat) R.name (p+1)) _ _ _
    rw [pos_name]
    exact Run.refl
  · rw [ite_eq_right slash]
    have ne : b.toNat ≠ 47 := fun eq => slash (UInt8.toNat_inj.mp eq)
    exact Run.yes (l := .scan) (decide_eq_true ne) trivial trivial Run.refl

private theorem walk (s : St) (n p c : Nat) (bs : Path) (words : Through s.mem p bs)
    (inside : p + bs.length < s.regs R.path + 4096) (bound : s.regs R.path < 10000000) :
    Run B.scan (pos s n p c) B.suffix (pos s (lastName n p bs) (p + bs.length) 0) [] := by
  induction bs generalizing n p c with
  | nil =>
    have safe : s.regs R.path + 4096 < 2^64 := by omega
    have addr : p < 33554432 := by omega
    have nul : s.mem p = 0 := words
    refine Run.no (decide_eq_false (Nat.not_le.mpr inside)) trivial ⟨trivial,trivial,safe⟩ ?_
    refine Run.assign ⟨trivial,addr⟩ (Run.yes (l := .suffix) (decide_eq_true nul) trivial trivial ?_)
    change Run B.suffix (setReg (pos s n p c) R.ch (s.mem p)) _ _ _
    rw [pos_ch,nul]
    exact Run.refl
  | cons b bs ih =>
    rw [List.length_cons,show p + (bs.length + 1) = p + 1 + bs.length by omega] at inside ⊢
    obtain ⟨value,nz,tail⟩ := words
    exact (advance s n p c b value nz (by omega) bound).thenSilent (ih _ _ _ tail inside)

def scanned (s : St) (path : Path) (r : Root) : St :=
  pos (initial s) (s.mem 70 + r.dir.length) (s.mem 70 + path.length) 0

variable {path : Path} {r : Root}

theorem scan (s : St) (h : Input s.mem path r) :
    Run B.root_path (initial s) B.suffix (scanned s path r) [] := by
  have high := h.root.high
  have len := h.valid.short
  have loop := walk (initial s) (s.mem 70) (s.mem 70) ((initial s).regs R.ch) path
    h.root.initial (show s.mem 70 + path.length < s.mem 70 + 4096 by omega)
    (show s.mem 70 < 10000000 by omega)
  rw [name_eq h.valid] at loop
  refine Run.assign trivial (Run.assign trivial (Run.label ?_))
  have startPos : pos (initial s) (s.mem 70) (s.mem 70) ((initial s).regs R.ch) =
      setReg (setReg (initial s) R.name (s.mem 70)) R.p (s.mem 70) := by
    refine NamedScalar.State.ext ?_ rfl
    funext i
    by_cases eq : i = R.ch
    · subst i; rfl
    · exact ite_eq_right eq
  rw [startPos] at loop
  exact loop

/-! The comparison consumes equal bytes one at a time. The two address
checks are independent, even if a caller reuses part of the root as its
literal. The loop stops after the fifth byte, not at the next NUL. -/

private theorem compare_bytes (s : St) (pHi : s.regs R.p < 10000000)
    (qHi : s.regs R.q + 5 < 10000000) (i : Nat) (b : UInt8) (bs : Path)
    (left : Through s.mem (s.regs R.p - 5 + i) (b :: bs))
    (right : Through s.mem (s.regs R.q + i) (b :: bs)) (length : i + bs.length + 1 = 5) :
    Run B.suffix_test (setReg s R.i i) B.extension_found (setReg s R.i 5) [] := by
  induction bs generalizing i b
  all_goals
    rw [Through] at left right
    have same := left.1.trans right.1.symm
    have addr : s.regs R.p - 5 + i < 33554432 := by omega
    have lit : s.regs R.q + i < 33554432 := by omega
    have add : s.regs R.p - 5 + i < 2^64 := by omega
    have index : s.regs R.q + i < 2^64 := by omega
    have inc : i+1 < 2^64 := by omega
    refine Run.no (decide_eq_false (fun ne => ne same))
      ⟨⟨⟨trivial,trivial⟩,trivial,add⟩,addr⟩ ⟨⟨trivial,trivial,index⟩,lit⟩ ?_
    refine Run.assign ⟨trivial,trivial,inc⟩ ?_
    change Run _ (setReg (setReg s R.i i) R.i (i+1)) _ _ _
    rw [overwrite]
  case nil =>
    have done : i+1 = 5 := length
    have stop : ¬ i+1 < 5 := by omega
    refine Run.no (decide_eq_false stop) trivial trivial ?_
    rw [done]
    exact Run.refl
  case cons c cs ih =>
    rw [List.length_cons] at length
    have more : i+1 < 5 := by omega
    refine Run.yes (l := .suffix_test) (decide_eq_true more) trivial trivial ?_
    exact ih (i+1) c left.2.2 right.2.2 (by omega)

private def lookup (s : St) := setReg (setReg s R.ext 0) R.q (s.mem 1013)

def marked (s : St) := setReg (setReg (lookup s) R.i 5) R.ext (s.regs R.p - 5)

private theorem recognize (s : St) (long : s.regs R.name + 5 < s.regs R.p)
    (pHi : s.regs R.p < 10000000) (qHi : s.mem 1013 + 5 < 10000000)
    (left : Through s.mem (s.regs R.p - 5) suffix)
    (right : Through s.mem (s.mem 1013) suffix) :
    Run B.suffix s B.read_source (marked s) [] := by
  have safe : s.regs R.name + 5 < 2^64 := by omega
  have loop := compare_bytes (lookup s) pHi qHi 0 46 [102,111,114,109] left right rfl
  refine Run.assign trivial ?_
  refine Run.no (decide_eq_false (Nat.not_le.mpr long)) trivial ⟨trivial,trivial,safe⟩ ?_
  refine Run.assign ⟨trivial,show 1013 < 33554432 by decide⟩ ?_
  refine Run.assign trivial (Run.label (loop.thenSilent ?_))
  exact Run.assign ⟨trivial,trivial⟩ (Run.label Run.refl)

theorem offset (valid : r.Valid path) (p : Nat) :
    p + path.length - 5 = p + r.dir.length + r.stem.length := by
  rw [valid.raw, List.length_append, List.length_append, show suffix.length = 5 from rfl]
  omega

/-- In particular `.form` is not treated as a nonempty stem. Both the
strict basename check and every character match come from `Root.Valid`
and the two caller strings, not from assumed branch directions. -/
theorem extension (s : St) (h : Input s.mem path r) :
    Run B.suffix (scanned s path r) B.read_source (marked (scanned s path r)) [] := by
  have raw := h.root.initial
  rw [h.valid.raw] at raw
  have name := HostPath.Through.suffix (front := r.dir) raw
  have ext := HostPath.Through.suffix (front := r.stem) name
  have long : s.mem 70 + r.dir.length + 5 < s.mem 70 + path.length := by
    have := List.length_pos_iff.mpr h.valid.nonempty
    rw [h.valid.raw, List.length_append, List.length_append, show suffix.length = 5 from rfl]
    omega
  refine recognize _ long h.root.high h.literal.high ?_ h.literal.initial
  change Through (initialMemory s.mem) (s.mem 70 + path.length - 5) suffix
  rw [offset h.valid]
  exact ext

end FormLang.Stage2.HostedCompile.Entry
