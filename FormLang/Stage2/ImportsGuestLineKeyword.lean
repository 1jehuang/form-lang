import FormLang.Stage2.ImportsGuestLineRow
import FormLang.Stage2.ImportsGuestLineParse

/-! The three unrolled keyword tests all branch on the first mismatching
byte. Match the actual branch lists by reduction and prove their behavior
once, for arbitrary candidate bytes of the same length. -/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost SelfHost.Stage1
open ProofSource (ascii)

namespace Keyword

variable {s : St} {k row : Cells}

private def lit (n : Nat) := Fin.ofNat (2^64) n

private def addr (i : Nat) : NamedScalar.Expr 19 true :=
  if i = 0 then .reg R.start else .bin (.reg R.start) .add (.lit (lit i))

private def test (i c : Nat) : NamedControl.Test 19 :=
  ⟨.load (addr i), .ne, .lit (lit c)⟩

private def checks (q : Cursor) (i : Nat) : Cells → Cursor
  | [] => q
  | c :: cs => .branch (test i c) Label.localLine.bytes :: checks q (i + 1) cs

private theorem holds {x c i : Nat} (read : s.mem (s.regs R.start + i) = x)
    (ix : i < 2^64) (byte : c < 2^64) : (test i c).holds s = decide (x ≠ c) := by
  have ptr : (addr i).eval s = s.regs R.start + i := by
    unfold addr
    split
    · rename_i e; rw [e]; rfl
    · change s.regs R.start + (i % 2^64) = _
      rw [Nat.mod_eq_of_lt ix]
  change decide (s.mem ((addr i).eval s) ≠ c % 2^64) = _
  rw [ptr, read, Nat.mod_eq_of_lt byte]

private theorem match_bytes (q : Cursor) (i : Nat) (word : Cells)
    (data : At s.mem (s.regs R.start + i) k) (len : k.length = word.length)
    (endIx : i + word.length < 2^64) (ok : ∀ c ∈ word, c < 2^64) :
    Run (checks q i word) s (if k = word then q else B.localLine) s := by
  induction word generalizing k i with
  | nil =>
    have : k = [] := List.length_eq_zero_iff.mp len
    rw [ite_eq_left this]; exact Run.refl
  | cons c cs ih =>
    cases k with
    | nil => simp at len
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at len
      rw [List.length_cons] at endIx
      obtain ⟨hd, tl⟩ := At_cons.mp data
      obtain ⟨byte, bs⟩ := List.forall_mem_cons.mp ok
      have cmp := holds hd (by omega) byte
      rw [checks]
      by_cases eq : x = c
      · subst c
        simp only [List.cons.injEq, true_and]
        exact Run.no (cmp.trans (decide_eq_false (not_not_intro rfl)))
          (ih (i + 1) (by rw [← Nat.add_assoc]; exact tl) len (by omega) bs)
      · rw [ite_eq_right (by simp [eq])]
        exact Run.yes (l := .localLine) (cmp.trans (decide_eq_true eq)) Run.refl

private theorem definition (data : At s.mem (s.regs R.start) k) (len : k.length = 3) :
    Run B.definition s (if k = ascii "def" then B.proof else B.localLine) s := by
  have path := match_bytes (s := s) (k := k) (B.definition.drop 3) 0 (ascii "def") data len
    (by decide +kernel) (by decide +kernel)
  split
  · rename_i eq
    rw [ite_eq_left eq] at path
    exact path.trans (Run.jump (l := .proof) Run.refl)
  · rename_i ne; rw [ite_eq_right ne] at path; exact path

private theorem theorem_kw (data : At s.mem (s.regs R.start) k) (len : k.length = 7) :
    Run B.theorem_kw s (if k = ascii "theorem" then B.proof else B.localLine) s := by
  have path := match_bytes (s := s) (k := k) (B.theorem_kw.drop 7) 0 (ascii "theorem") data len
    (by decide +kernel) (by decide +kernel)
  split
  · rename_i eq
    rw [ite_eq_left eq] at path
    exact path.trans (Run.label Run.refl)
  · rename_i ne; rw [ite_eq_right ne] at path; exact path

private theorem import_kw (data : At s.mem (s.regs R.start) k) (len : k.length = 6) :
    Run (B.keyword.drop 4) s (if k = ascii "import" then B.keyword.drop 10 else B.localLine) s :=
  match_bytes (s := s) (k := k) (B.keyword.drop 10) 0 (ascii "import") data len
    (by decide +kernel) (by decide +kernel)

private theorem dispatch (data : At s.mem (s.regs R.start) k)
    (edge : s.regs R.split = s.regs R.start + k.length) (ordinary : k ≠ ascii "import") :
    Run (B.keyword.drop 1) s (if declares k then B.proof else B.localLine) s := by
  by_cases three : k.length = 3
  · have other : k ≠ ascii "theorem" := by
      rintro rfl; contradiction
    have dst : declares k = true ↔ k = ascii "def" := by simp [declares, other]
    simp only [dst]
    exact Run.yes (l := .definition) (decide_eq_true (show s.regs R.split = s.regs R.start + 3
      by rw [edge, three])) (definition data three)
  have nd : k ≠ ascii "def" := fun eq => three (by rw [eq]; rfl)
  refine Run.no (decide_eq_false (show s.regs R.split ≠ s.regs R.start + 3 by omega)) ?_
  by_cases seven : k.length = 7
  · have dst : declares k = true ↔ k = ascii "theorem" := by simp [declares, nd]
    simp only [dst]
    exact Run.yes (l := .theorem_kw) (decide_eq_true (show s.regs R.split = s.regs R.start + 7
      by rw [edge, seven])) (theorem_kw data seven)
  have nt : k ≠ ascii "theorem" := fun eq => seven (by rw [eq]; rfl)
  have dst : declares k = false := by simp [declares, nd, nt]
  rw [ite_eq_right (by simp [dst])]
  refine Run.no (decide_eq_false (show s.regs R.split ≠ s.regs R.start + 7 by omega)) ?_
  by_cases six : k.length = 6
  · have path := import_kw data six
    rw [ite_eq_right ordinary] at path
    exact Run.no (decide_eq_false (not_not_intro (show s.regs R.split = s.regs R.start + 6
      by rw [edge, six]))) path
  exact Run.yes (l := .localLine)
    (decide_eq_true (show s.regs R.split ≠ s.regs R.start + 6 by omega)) Run.refl

private theorem word (h : Span s row) : At s.mem (s.regs R.start) (key (text row)) := by
  have data := h.text
  rw [← words_split (text row)] at data
  exact (At_append.mp data).1

theorem reference (h : Span s row) (isImport : key (text row) = ascii "import") :
    Run B.keyword s (B.keyword.drop 10) (setReg s R.kind 1) := by
  have edge := h.split
  rw [isImport] at edge
  change s.regs R.split = s.regs R.start + 6 at edge
  have path := import_kw (s := setReg s R.kind 1) (k := key (text row)) (word (s := s) h)
    (by rw [isImport]; rfl)
  rw [ite_eq_left isImport] at path
  exact Run.assign (Run.no (decide_eq_false (show s.regs R.split ≠ s.regs R.start + 3 by omega))
    (Run.no (decide_eq_false (show s.regs R.split ≠ s.regs R.start + 7 by omega))
      (Run.no (decide_eq_false (not_not_intro edge)) path)))

theorem locals (h : Span s row) (ordinary : key (text row) ≠ ascii "import") :
    ∃ t, Run B.keyword s B.localLine t ∧ Stable s t ∧ t.regs R.p = s.regs R.p ∧
      Span t row ∧ t.regs R.kind = if declares (key (text row)) then 2 else 1 := by
  let a := setReg s R.kind 1
  have path := dispatch (s := a) (word (s := s) h) h.split ordinary
  have carry {t : St} (mem : t.mem = s.mem) (p : t.regs R.p = s.regs R.p)
      (line : t.regs R.line = s.regs R.line) (start : t.regs R.start = s.regs R.start)
      (stop : t.regs R.stop = s.regs R.stop) (edge : t.regs R.split = s.regs R.split) :
      Span t row := by
    constructor <;> simp only [mem, p, line, start, stop, edge]
    · exact h.raw
    · exact h.floor
    · exact h.start
    · exact h.stop
    · exact h.split
    · exact h.bound
    · exact h.text
  split at path
  · rename_i yes
    exact ⟨setReg a R.kind 2, Run.assign (path.trans (Run.assign (Run.label Run.refl))),
      ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩, rfl, carry rfl rfl rfl rfl rfl rfl,
      (ite_eq_left yes).symm⟩
  · rename_i no
    exact ⟨a, Run.assign path, ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩, rfl,
      carry rfl rfl rfl rfl rfl rfl, (ite_eq_right no).symm⟩

end Keyword
end FormLang.Stage2.ImportsGuest.Line
