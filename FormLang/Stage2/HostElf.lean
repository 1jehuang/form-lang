import FormLang.Stage2.HostFile
import FormLang.Stage2.NativeFileHandoff

/-! Scalar ELF selection in bootstrap/compile.form and bootstrap/driver.form.
Start after the compiler's last store. The candidate must pass the ISA
cursor and whole-record test, the ELF bounds, every cell width check and
the host service's exact span check. Model the proof callback separately:
a successful proof verdict is not itself a soundness assumption. -/
namespace FormLang.Stage2.HostFile
open Artifact (Bytes)
open NativeBootstrap NativePublication SelfHost

private def isaGuard (ip n : Nat) : Bool :=
  if ip < 2097152 then false else
  let w := ip - 2097152
  decide (w ≤ n+n+n+n ∧ w % 4 = 0)

private def elfGuard (ep : Nat) : Bool := decide (5248000 < ep ∧ ep ≤ 5489664)

private theorem isaGuard_exact (ip n : Nat) : isaGuard ip n = true ↔
    2097152 ≤ ip ∧ ip ≤ 2097152 + 4*n ∧ (ip-2097152) % 4 = 0 := by
  unfold isaGuard
  split <;> simp <;> omega

private def checkedPack (cells : List Nat) (w : Nat) : Option Bytes := do
  let bytes ← HostPacking.pack32 cells
  let bounds ← HostPacking.measure 3700000 ((w+w)+(w+w)) 4
  if bounds.count = w then some bytes else none

/-- Scalar branch of compiled, isa_copy, elf and copy_elf. Offsets of the
ELF cells are relative to NativeElf.base, not to the start of the payload. -/
def candidate (m : Nat → Nat) (n : Nat) : Option Bytes :=
  if isaGuard (m 2097151) n && elfGuard (m 5242879) then checkedPack (words m) (count m)
  else none

private theorem measure_elf {w : Nat} (fits : w ≤ 246784) :
    HostPacking.measure 3700000 ((w+w)+(w+w)) 4 = some ⟨w, (4*w)/8⟩ := by
  apply HostPacking.measure_exact.mpr
  exact ⟨by omega, .inr (.inl rfl), by decide, by decide, by dsimp; omega,
    by dsimp; omega, by dsimp; omega⟩

private theorem cursor_guard (m : Nat → Nat) (n : Nat) :
    (isaGuard (m 2097151) n && elfGuard (m 5242879)) = true ↔ formOK m n ∧ elfOK m := by
  rw [Bool.and_eq_true, isaGuard_exact, elfGuard, decide_eq_true_eq]
  rfl

private theorem count_bound {m} (h : elfOK m) : count m ≤ 246784 := by
  have cap : m 5242879 ≤ 5489664 := h.2
  change m 5242879 - 5242880 ≤ 246784
  omega

private theorem checkedPack_eq (cells : List Nat) {w} (fits : w ≤ 246784) :
    checkedPack cells w = Artifact.packElf cells := by
  simp only [checkedPack, measure_elf fits, HostPacking.pack32_exact,
    Option.bind_eq_bind, Option.bind_some, ite_true]
  cases Artifact.packElf cells <;> rfl

theorem candidate_exact {m n file} : candidate m n = some file ↔
    formOK m n ∧ elfOK m ∧ narrowOK m ∧ output m = file := by
  unfold candidate
  split
  · rename_i h
    obtain ⟨form, elf⟩ := (cursor_guard m n).mp h
    rw [checkedPack_eq _ (count_bound elf), Artifact.packElf_exact,
      and_iff_right form, and_iff_right elf]
    exact and_congr_right fun _ => eq_comm
  · rename_i h
    exact iff_of_false (by simp) (fun g => h ((cursor_guard m n).mpr ⟨g.1,g.2.1⟩))

/-- Optional --reference checks use the same width and actual word count.
A missing descriptor is a failed read, distinct from an omitted flag. -/
inductive Reference where
  | omitted
  | failed
  | supplied (o : Read)

def referenceOK (ref : Reference) (bytes : Bytes) : Bool :=
  match ref with
  | .omitted => true
  | .failed => false
  | .supplied o =>
    match read 8000000 bytes.length 4 o with
    | none => false
    | some cells => o.size == bytes.length && cells == HostPacking.unpack 4 bytes (bytes.length/4)

theorem reference_exact {bytes : Bytes} {o : Read} (aligned : bytes.length % 4 = 0)
    (pass : referenceOK (.supplied o) bytes) : o.contents = bytes := by
  simp only [referenceOK] at pass
  split at pass <;> try contradiction
  rename_i cells ok
  obtain ⟨_, _, _, _, _, packed⟩ := read_exact ok
  rw [(beq_iff_eq.mp (Bool.and_eq_true_iff.mp pass).2),
    HostPacking.pack_unpack (Or.inr (Or.inl rfl) : HostPacking.Width 4)
      (by omega : bytes.length = 4 * (bytes.length / 4))] at packed
  exact (Option.some.inj packed).symm

structure Request where
  name : List Char
  suffix : List Char
  check : Bytes → Bool
  ref : Reference
  io : Option Write

/-- Check all jobs and any reference *before* creating a staging file. -/
def install (d : Directory) (r : Request) (m : Nat → Nat) (size : Nat) : Bool × Directory :=
  match candidate m size with
  | none => (false, d)
  | some bytes => if r.check bytes && referenceOK r.ref bytes then
      publish d r.name r.suffix .regular bytes r.io
    else (false, d)

def Accepted (d : Directory) (r : Request) (file : Bytes) : Prop :=
  r.check file ∧ referenceOK r.ref file ∧
    ∃ o, r.io = some o ∧ Ready d r.name r.suffix .regular file o

/-- No artifact is assumed correct here. Even for arbitrary dirty memory,
the **same** bytes pass all checks and reach the destination or the old
directory entry is preserved. -/
theorem install_exact (d r m size) :
    let result := install d r m size
    (result.1 = true ↔ formOK m size ∧ elfOK m ∧ narrowOK m ∧ Accepted d r (output m)) ∧
      result.2 r.name = if result.1 then some (output m) else d r.name := by
  cases h : candidate m size with
  | none =>
    have no : ¬(formOK m size ∧ elfOK m ∧ narrowOK m) := by
      intro g
      have someFile := candidate_exact.mpr ⟨g.1, g.2.1, g.2.2, rfl⟩
      rw [h] at someFile; contradiction
    simp only [install, h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨iff_of_false id (fun g => no ⟨g.1, g.2.1, g.2.2.1⟩), trivial⟩
  | some file =>
    obtain ⟨form, elf, narrow, out⟩ := candidate_exact.mp h
    simp only [install, h, out, and_iff_right form, and_iff_right elf, and_iff_right narrow, Accepted, Bool.and_eq_true]
    split
    · rename_i ok
      simpa only [ok.1, ok.2, true_and] using publish_exact d r.name r.suffix .regular file r.io
    · rename_i no
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨iff_of_false id (fun g => no ⟨g.1, g.2.1⟩), trivial⟩

theorem install_commit {m size file} (commit : Commit m size file) (d r) :
    let result := install d r m size
    (result.1 = true ↔ Accepted d r file) ∧
      result.2 r.name = if result.1 then some file else d r.name := by
  obtain ⟨form, elf, narrow, out⟩ := commit.valid
  simpa only [and_iff_right form, and_iff_right elf, and_iff_right narrow, out] using install_exact d r m size

/-- A stale reference and any failed proof prevent even creation of the
sibling. There is no false failure *after* a successful rename. -/
theorem rejected_before_stage {m size file} (commit : Commit m size file) (d r)
    (bad : r.check file = false ∨ referenceOK r.ref file = false) :
    install d r m size = (false, d) := by
  rw [install, candidate_exact.mpr commit.valid]
  rcases bad with h | h <;> simp [h]

/-- A supplied reference matches the entire file actually installed. -/
theorem installed_reference {d r m size o} (ref : r.ref = Reference.supplied o)
    (ok : (install d r m size).1 = true) :
    (install d r m size).2 r.name = some o.contents := by
  obtain ⟨pass, state⟩ := install_exact d r m size
  have same := (pass.mp ok).2.2.2.2.1
  rw [ref] at same
  have aligned : (output m).length % 4 = 0 := by rw [output_length]; omega
  rw [state, ite_eq_left ok, reference_exact aligned same]

/-- The exact input the host puts in compiler RAM, including byte/span
validation. The compiler's parser still decides whether it is a program. -/
def source (o : Read) : Option (List Nat) := do
  let cs ← read 3500000 131072 1 o
  if cs.isEmpty || cs.contains 0 then none else some cs

theorem source_exact {o cells} (h : source o = some cells) :
    cells = Artifact.codes o.contents ∧ Artifact.input o.contents = some (Artifact.framed o.contents) := by
  obtain ⟨cs, readOK, rest⟩ := Option.bind_eq_some_iff.mp h
  have eq := root_codes readOK
  obtain ⟨_, len, cap, _⟩ := read_exact readOK
  split at rest <;> try contradiction
  cases rest
  rename_i guard
  refine ⟨eq, ?_⟩
  rw [Artifact.input, ite_eq_left]
  simp [eq, Artifact.codes] at guard
  refine ⟨List.length_pos_iff.mpr guard.1, len ▸ cap, ?_⟩
  intro mem
  exact guard.2 _ mem rfl

end FormLang.Stage2.HostFile
