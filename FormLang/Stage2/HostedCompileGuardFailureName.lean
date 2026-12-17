import FormLang.Stage2.HostedCompileGuardFailureRoom

/-! Execute the first two guard stops of a reached request. At 250
characters the next load is decisive: a NUL still takes the extension
branch, but an additional letter leaves diagnostic 26 and does not even
read the suffix literal. Exhaustion of `left` is tested only after the
suffix is written, with diagnostic 22. -/
namespace FormLang.Stage2.HostedCompile.Resolve.GuardFailure
open SelfHost SelfHost.Stage1
open Artifact (codes)
open ProofInbox (Root Path cursor data suffix identifier_bytes)
open ProofImports (File identifier)
open ProofDriver (write write_out)
open ProofJobs (Cells)
open SiblingName (identified entered suffixed afterLiteral free_low)

variable {q : Path} {r : Root} {s : St} {files more : List File} {name unused xs : Cells}

private theorem prefixId {rest : Cells} (id : identifier (xs ++ rest) = true) (ne : xs ≠ []) :
    identifier xs = true := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    simp only [List.cons_append,identifier,Bool.and_eq_true,List.all_append] at id ⊢
    exact ⟨id.1,id.2.1⟩

private theorem lengthCut (id : identifier name = true) (long : 250 < name.length) :
    ∃ xs x rest, name = xs ++ x :: rest ∧ xs.length = 250 ∧ identifier xs = true ∧ x ≠ 0 := by
  have split := List.take_append_drop 250 name
  rw [List.drop_eq_getElem_cons long] at split
  have len : (name.take 250).length = 250 := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have valid := (identifier_bytes id).2 name[250] (List.getElem_mem long)
  refine ⟨_,_,_,split.symm,len,?_,by omega⟩
  exact prefixId (split.symm ▸ id) (List.length_pos_iff.mp (by omega))

private theorem frame (valid : r.Valid q) (size : xs.length ≤ 250) (i : Nat)
    (off : i < 200000 ∨ 300000 ≤ i) (low : i < 400000) :
    (identified s r files xs).mem i = Isa.upd s.mem 75 26 i := by
  change write (write (write (Isa.upd s.mem 75 26) 200000 (codes r.dir))
    (200000 + r.dir.length) xs) (cursor files).free xs i = _
  have := valid.short
  rw [valid.raw,List.length_append] at this
  have := free_low files
  have len : (codes r.dir).length = r.dir.length := List.length_map _
  rw [write_out (by omega),write_out (by omega),write_out (by omega)]

private theorem args (valid : r.Valid q) (size : xs.length ≤ 250) :
    Arguments s (identified s r files xs) := by
  intro i cell
  unfold DriverWord at cell
  rw [frame valid size i (by omega) (by omega),Isa.upd,ite_eq_right (by omega)]

/-- No separation from an extended pathname buffer is needed on this
branch: the suffix is not used and no file service is entered. -/
theorem letters (h : Queue s q r files ((name,unused) :: more)) (id : identifier name = true)
    (room : data (cursor files) name < 2497152 - 1) (long : 250 < name.length) :
    ∃ t, Run B.request s B.halt t [] ∧ Arguments s t ∧ t.mem 75 = 26 := by
  obtain ⟨xs,x,rest,split,len,ok,nz⟩ := lengthCut id long
  have wire := h.split.1
  rw [split,List.append_assoc,List.cons_append,← List.singleton_append,← List.append_assoc] at wire
  have stop := h.split.2.2
  have high := h.high
  unfold data at room
  have read := SiblingName.inspectLetters h.valid h.root h.rootApart h.name (At_append.mp wire).1
    h.low (by omega) h.high h.free h.bound ok (by omega) (by omega)
  have cap : s.regs R.start + xs.length ≥ s.regs R.start + 250 := by omega
  have safe : s.regs R.start + 250 < 2^64 := by omega
  refine ⟨_,read.thenSilent (Run.no (decide_eq_false nz) trivial trivial
    (Run.yes (l := .halt) (decide_eq_true cap) trivial ⟨trivial,trivial,safe⟩ Run.refl)),?_,?_⟩
  · exact args (s := s) (files := files) h.valid (Nat.le_of_eq len)
  · exact frame (s := s) (files := files) h.valid (Nat.le_of_eq len) 75 (.inl (by decide)) (by decide)

/-- Account for all 250 possible letters on top of a directory which
already occurs in a legal root path including the suffix. -/
theorem span (valid : r.Valid q) (size : name.length ≤ 250) :
    r.dir.length + name.length + suffix.length < 4346 := by
  have := valid.short
  rw [valid.raw,List.length_append,List.length_append] at this; omega

private theorem suffixArgs (valid : r.Valid q) (size : name.length ≤ 250) :
    Arguments s (suffixed s r files name) := by
  intro i cell
  have prior := args (s := s) (files := files) valid size i cell
  change write (Isa.upd (identified s r files name).mem ((cursor files).free + name.length) 0)
    (200000 + r.dir.length + name.length) (codes suffix ++ [0]) i = _
  have := span valid size
  have := free_low files
  unfold DriverWord at cell
  rw [write_out (by rw [List.length_append,List.length_singleton,codes,List.length_map]; omega),
    Isa.upd,ite_eq_right (by omega)]
  exact prior

/-- Separation here refers to the actual last NUL, not just the 4096
words the file service can subsequently scan. -/
theorem appendName (h : Queue s q r files ((name,unused) :: more)) (id : identifier name = true)
    (room : data (cursor files) name < 2497152 - 1) (size : name.length ≤ 250)
    (apart : s.mem 1013 + suffix.length < 200000 ∨
      200000 + r.dir.length + name.length + suffix.length < s.mem 1013) :
    Run B.request s afterLiteral (suffixed s r files name) [] ∧
    Arguments s (suffixed s r files name) := by
  have end_le := Nat.le.intro h.split.2.2
  have read := SiblingName.inspectLetters h.valid h.root h.rootApart h.name h.split.1 h.low
    end_le h.high h.free h.bound id size (by unfold data at room; omega)
  have append := SiblingName.appendLiteralFrom id room (Nat.le_trans end_le h.high) h.literal
    apart h.literalApart.records (span h.valid size)
  exact ⟨read.thenSilent (SiblingName.nameTerminator.thenSilent append),suffixArgs h.valid size⟩

theorem exhausted (none : s.regs R.left = 0) :
    Run afterLiteral s B.halt (store s 75 22) [] ∧ Arguments s (store s 75 22) := by
  refine ⟨Run.slot (Run.yes (l := .halt) (decide_eq_true none) trivial trivial Run.refl),?_⟩
  intro i cell
  unfold DriverWord at cell
  exact ite_eq_right (show i ≠ 75 by omega)

end FormLang.Stage2.HostedCompile.Resolve.GuardFailure
