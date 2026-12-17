import FormLang.Stage2.HostedCompileSiblingNameDirectory

/-! The resolver's name stream is not trusted as a branch trace. Execute
all character checks, using the stricter initial alphabet at `stem`. The
accepted character is written first to the pathname and then to the record. -/
namespace FormLang.Stage2.HostedCompile.SiblingName
open SelfHost SelfHost.Stage1
open Artifact (codes)
open ProofInbox (Path Root cursor guards_iff)
open ProofDriver (RAM write write_preserves)
open ProofJobs (Cells)
open ProofImports (File identifier)

variable {s : St} {m : RAM} {a f dst c stem : Nat} {xs : Cells} {q : Path} {r : Root}
  {fs : List File} {name : Cells}

private def Legal (stem a c : Nat) : Prop :=
  c = 95 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 65 ≤ c ∧ c ≤ 90 ∨ a ≠ stem ∧ 48 ≤ c ∧ c ≤ 57

private def Letters (stem a : Nat) (xs : Cells) : Prop :=
  ∀ i (hi : i < xs.length), Legal stem (a+i) xs[i]

private theorem letters (a : Nat) (id : identifier name = true) : Letters a a name := by
  cases name with
  | nil => contradiction
  | cons x xs =>
    simp only [identifier,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      ProofSource.identChar] at id
    intro i hi
    unfold Legal
    cases i with
    | zero => rw [List.getElem_cons_zero]; omega
    | succ i =>
      rw [List.getElem_cons_succ]
      have inside : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have := id.2 xs[i] (List.getElem_mem inside)
      omega

private theorem Letters.tail (h : Letters stem a (c :: xs)) : Letters stem (a+1) xs := by
  intro i hi
  have val := h (i+1) (by simpa using hi)
  rw [List.getElem_cons_succ,show a + (i+1) = a+1+i by omega] at val
  exact val

/-- The source `start` and both destinations move in lockstep. -/
def copying (s : St) (m : RAM) (a f dst c : Nat) : St :=
  setReg (setReg (setReg (setReg (serve s m) R.ch c) R.free f) R.start a) R.q dst

private theorem copying_self (s : St) :
    copying s s.mem (s.regs R.start) (s.regs R.free) (s.regs R.q) (s.regs R.ch) = s := by
  have same (s : St) (r : Fin 23) : setReg s r (s.regs r) = s := by
    refine NamedScalar.State.ext ?_ rfl
    funext i
    by_cases hi : i = r <;> simp [setReg,HostPort.setReg,hi]
  unfold copying
  change setReg (setReg (setReg (setReg s R.ch (s.regs R.ch)) R.free (s.regs R.free))
    R.start (s.regs R.start)) R.q (s.regs R.q) = s
  rw [same,same,same,same]

private theorem loadChar (s : St) (m : RAM) (a f dst c x : Nat) :
    setReg (copying s m a f dst c) R.ch x = copying s m a f dst x := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases hc : i = R.ch
  · subst i; rfl
  simp only [copying,setReg,HostPort.setReg,ite_eq_right hc]

private theorem counters (s : St) (m : RAM) (a f dst c : Nat) :
    setReg (setReg (setReg (copying s m a f dst c) R.free (f+1)) R.start (a+1)) R.q (dst+1) =
    copying s m (a+1) (f+1) (dst+1) c := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases hq : i = R.q
  · subst i; rfl
  by_cases ha : i = R.start
  · subst i; rfl
  by_cases hf : i = R.free
  · subst i; rfl
  simp only [copying,setReg,HostPort.setReg,ite_eq_right hq,ite_eq_right ha,ite_eq_right hf]

/-- The loaded word is tested for NUL before enforcing the length cap. -/
def afterLoad := B.letter.drop 2

private theorem load (s : St) (m : RAM) (f dst c : Nat) (more : a < s.regs R.last)
    (hi : s.regs R.last ≤ 17825792 + 786432) :
    Run B.letter (copying s m a f dst c) afterLoad (copying s m a f dst (m a)) [] := by
  have rd : a < 33554432 := by omega
  rw [← loadChar s m a f dst c (m a)]
  exact Run.no (decide_eq_false (Nat.not_le.mpr more)) trivial trivial
    (Run.assign ⟨trivial,rd⟩ Run.refl)

private theorem validate (s : St) (ok : Legal (s.regs R.stem) (s.regs R.start) (s.regs R.ch))
    (size : s.regs R.start < s.regs R.stem + 250) (safe : s.regs R.stem + 250 < 2^64) :
    Run afterLoad s B.valid s [] := by
  unfold Legal at ok
  have nz : s.regs R.ch ≠ 0 := by omega
  refine Run.no (decide_eq_false nz) trivial trivial ?_
  refine Run.no (decide_eq_false (Nat.not_le.mpr size)) trivial ⟨trivial,trivial,safe⟩ ?_
  by_cases underscore : s.regs R.ch = 95
  · exact Run.yes (l := .valid) (decide_eq_true underscore) trivial trivial Run.refl
  refine Run.no (decide_eq_false underscore) trivial trivial ?_
  have small : ¬ s.regs R.ch > 122 := by omega
  refine Run.no (decide_eq_false small) trivial trivial ?_
  by_cases lower : s.regs R.ch ≥ 97
  · exact Run.yes (l := .valid) (decide_eq_true lower) trivial trivial Run.refl
  refine Run.no (decide_eq_false lower) trivial trivial ?_
  have cap : ¬ s.regs R.ch > 90 := by omega
  refine Run.no (decide_eq_false cap) trivial trivial ?_
  by_cases upper : s.regs R.ch ≥ 65
  · exact Run.yes (l := .valid) (decide_eq_true upper) trivial trivial Run.refl
  refine Run.no (decide_eq_false upper) trivial trivial ?_
  have later : s.regs R.start ≠ s.regs R.stem := by omega
  have digitHi : ¬ s.regs R.ch > 57 := by omega
  have digitLo : ¬ s.regs R.ch < 48 := by omega
  exact Run.no (decide_eq_false later) trivial trivial (Run.no (decide_eq_false digitHi)
    trivial trivial (Run.no (decide_eq_false digitLo) trivial trivial (Run.label Run.refl)))

private theorem doubleStore (s : St) (m : RAM) (c : Nat) (hi : a < 17825792 + 786432)
    (lo : 400000 ≤ f) (room : f < 2497152 - 2) (bound : s.regs R.bound = 2497152)
    (base : 200000 ≤ dst) (path : dst < 204346) :
    Run B.valid (copying s m a f dst c) B.letter
      (copying s (Isa.upd (Isa.upd m dst c) f c) (a+1) (f+1) (dst+1) c) [] := by
  have space : ¬ f ≥ s.regs R.bound - 2 := by omega
  have pathOff : dst ≠ 9999 := by omega
  have nameOff : f ≠ 9999 := by omega
  have wrPath : dst < 33554432 := by omega
  have wrName : f < 33554432 := by omega
  have incF : f+1 < 2^64 := by omega
  have incA : a+1 < 2^64 := by omega
  have incQ : dst+1 < 2^64 := by omega
  rw [← counters]
  refine Run.no (decide_eq_false space) trivial ⟨trivial,trivial⟩ ?_
  refine Run.store pathOff trivial trivial wrPath (Run.store nameOff trivial trivial wrName ?_)
  refine Run.assign ⟨trivial,trivial,incF⟩ (Run.assign ⟨trivial,trivial,incA⟩ ?_)
  exact Run.assign ⟨trivial,trivial,incQ⟩ (Run.jump (l := .letter) Run.refl)

/-- The pathname write for any later character commutes with this
character's record write. There is no overlap even at the endpoints. -/
private theorem commute (m : RAM) (c : Nat) (sep : dst + xs.length ≤ f) :
    write (Isa.upd m f c) dst xs = Isa.upd (write m dst xs) f c := by
  induction xs generalizing dst m with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at sep
    have swap : Isa.upd (Isa.upd m f c) dst x = Isa.upd (Isa.upd m dst x) f c := by
      funext i
      by_cases eq : i = f
      · subst i; simp only [Isa.upd,ite_eq_right (show f ≠ dst by omega)]
      · simp only [Isa.upd,ite_eq_right eq]
    rw [write,write,swap]
    exact ih _ (by omega)

private theorem loop (s : St) (c : Nat) {next : Nat} (stream : At m a (xs ++ [next]))
    (ok : Letters (s.regs R.stem) a xs) (low : 17825792 ≤ a)
    (stop : a + xs.length + 1 ≤ s.regs R.last) (hi : s.regs R.last ≤ 17825792 + 786432)
    (past : s.regs R.stem ≤ a) (size : a + xs.length ≤ s.regs R.stem + 250)
    (lo : 400000 ≤ f) (room : f + xs.length ≤ 2497152 - 2) (bound : s.regs R.bound = 2497152)
    (base : 200000 ≤ dst) (path : dst + xs.length < 204346) :
    Run B.letter (copying s m a f dst c) afterLoad
      (copying s (write (write m dst xs) f xs) (a + xs.length) (f + xs.length) (dst + xs.length) next) [] := by
  induction xs generalizing m a f dst c with
  | nil =>
    have first := load s m f dst c (show a < s.regs R.last from stop) hi
    rw [(At_cons.mp stream).1] at first
    exact first
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp stream
    rw [List.length_cons] at stop size room path ⊢
    have first := load s m f dst c (show a < s.regs R.last by omega) hi
    rw [head] at first
    have check := validate (copying s m a f dst x) (ok 0 (by simp))
      (show a < s.regs R.stem + 250 by omega) (show s.regs R.stem + 250 < 2^64 by omega)
    have store := doubleStore s m x (show a < 17825792 + 786432 by omega)
      lo (by omega) bound base (by omega)
    apply Run.silentThen (first.thenSilent (check.thenSilent store))
    rw [write,write,← commute (sep := show dst+1 + xs.length ≤ f by omega),
      show a + (xs.length+1) = a+1 + xs.length by omega,
      show f + (xs.length+1) = f+1 + xs.length by omega,
      show dst + (xs.length+1) = dst+1 + xs.length by omega]
    exact ih x (At_upd_out (At_upd_out tail (.inl (by omega))) (.inl (by omega)))
      ok.tail (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

def identified (s : St) (r : Root) (fs : List File) (name : Cells) : St :=
  let t := found s r
  let m := write (write t.mem (200000 + r.dir.length) name) (cursor fs).free name
  copying (setReg t R.stem (s.regs R.start)) m (s.regs R.start + name.length)
    ((cursor fs).free + name.length) (200000 + r.dir.length + name.length) 0

/-- Copy a validated prefix and fetch just one more word. No pathname
length check is inserted here: the loop can extend 250 words beyond the
directory, even when the resulting pathname will fail at the file slot. -/
theorem inspectLetters {next : Nat} (valid : r.Valid q)
    (root : Entry.Placed s.mem (s.regs R.path) q) (away : Apart (s.regs R.path) q)
    (ptr : s.regs R.name = s.regs R.path + r.dir.length)
    (stream : At s.mem (s.regs R.start) (name ++ [next])) (low : 17825792 ≤ s.regs R.start)
    (stop : s.regs R.start + name.length + 1 ≤ s.regs R.last)
    (high : s.regs R.last ≤ 17825792 + 786432) (free : s.regs R.free = (cursor fs).free)
    (bound : s.regs R.bound = 2497152) (id : identifier name = true) (count : name.length ≤ 250)
    (room : (cursor fs).free + name.length ≤ 2497152 - 2) :
    Run B.request s afterLoad (setReg (identified s r fs name) R.ch next) [] := by
  let t := setReg (found s r) R.stem (s.regs R.start)
  have size : r.dir.length < 4096 := by
    have := valid.short
    rw [valid.raw,List.length_append] at this; omega
  have unread : At t.mem (s.regs R.start) (name ++ [next]) := by
    refine write_preserves (At_upd_out stream (.inl (by omega))) (.inr ?_)
    rw [codes,List.length_map]; omega
  have lo : 400000 ≤ (cursor fs).free := Nat.le_add_right _ _
  have run := loop t (s.regs R.ch) unread (letters _ id) low stop high
    (Nat.le_refl _) (show s.regs R.start + name.length ≤ s.regs R.start + 250 by omega)
    lo room bound (show 200000 ≤ 200000 + r.dir.length by omega) (by omega)
  have init : copying t t.mem (s.regs R.start) (cursor fs).free (200000 + r.dir.length)
      (s.regs R.ch) = t := by
    rw [← free]
    exact copying_self t
  rw [init] at run
  unfold identified
  rw [loadChar]
  exact (directoryFrom valid root away ptr).thenSilent (Run.assign trivial (Run.label run))

theorem nameTerminator : Run afterLoad (setReg (identified s r fs name) R.ch 0)
    B.extension (identified s r fs name) [] := by
  unfold identified
  rw [loadChar]
  exact Run.yes (l := .extension) (decide_eq_true (rfl : 0 = 0)) trivial trivial Run.refl

theorem identify (h : Input s q r fs name) :
    Run B.request s B.extension (identified s r fs name) [] := by
  have room := (guards_iff.mp h.guards).2.2.2
  unfold ProofInbox.data at room
  have run := inspectLetters h.valid h.root h.rootApart h.namePtr h.stream h.low h.end_le h.high
    h.free h.bound h.request.id h.request.size (by omega)
  exact run.thenSilent nameTerminator

end FormLang.Stage2.HostedCompile.SiblingName
