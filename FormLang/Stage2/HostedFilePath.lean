import FormLang.Stage2.HostedFilePathPack

/-!
# Slot 20: pathname outcome for `bootstrap/files.form`, lines 36..79

The control target and chronological actions are functions of the caller
snapshot, not of assumed guard outcomes. The witness is a safe source path
using the file port's command-5 transfer semantics. No syscall response or
filesystem property is needed here. Translation of RAM and execution of
the command by a concrete host are separate obligations.
-/
namespace FormLang.Stage2.HostedFile.Path
open HostPort
open Artifact (Bytes)
open HostPath (Parts Through pathname)

def target (s : St) : Cursor :=
  if (pathname s.mem (s.regs R.path) (s.regs R.mode)).isSome then B.dispatch else B.halt

def packs (path mode : Nat) (a : Parts) : List Action :=
  if mode ≤ 2 then [.pack 51000 path (a.raw.length + 1) 1 (a.raw ++ [0])]
  else [.pack 52000 (path + a.dir.length) (a.name.length + 1) 1 (a.name ++ [0]),
    .pack 51000 60000 (a.parent.length + 1) 1 (a.parent ++ [0])]

def actions (s : St) : List Action :=
  match pathname s.mem (s.regs R.path) (s.regs R.mode) with
  | none => []
  | some a => packs (s.regs R.path) (s.regs R.mode) a

/-- `name` remains a pointer to the original caller words, so stage naming
can inspect the first byte without decoding the packed basename. -/
structure Packed (s t : St) (a : Parts) : Prop where
  name : t.regs R.name = s.regs R.path + a.dir.length
  low : 100000 ≤ t.regs R.name
  high : t.regs R.name < 10000000
  head : a.name.head? = some (t.mem (t.regs R.name)).toUInt8
  dot : t.mem (t.regs R.name) = 46 ↔ a.name.head? = some 46
  input : s.regs R.mode ≤ 2 → bytes t.mem 51000 (a.raw.length + 1) = a.raw ++ [0]
  parent : 2 < s.regs R.mode → bytes t.mem 51000 (a.parent.length + 1) = a.parent ++ [0]
  base : 2 < s.regs R.mode → bytes t.mem 52000 (a.name.length + 1) = a.name ++ [0]
  words : Through t.mem (t.regs R.name) a.name

structure Post (s t : St) (es : List Event) : Prop where
  mode : t.regs R.mode = s.regs R.mode
  size : t.regs R.size = s.regs R.size
  width : t.regs R.width = s.regs R.width
  data : t.regs R.data = s.regs R.data
  diag : t.mem 50007 = 2
  keeps : ∀ i, (i < 9995 ∨ 9999 < i) → i ≠ 50007 → (i < 51000 ∨ 53000 ≤ i) →
    (i < 60000 ∨ 64096 ≤ i) → Keeps s t es i
  success : ∀ a, pathname s.mem (s.regs R.path) (s.regs R.mode) = some a → Packed s t a

/-! ## The frame through the one- and two-command suffixes -/

private structure Stable (t u : St) (es : List Event) : Prop where
  regs : ∀ r, r ≠ R.p → r ≠ R.path → u.regs r = t.regs r
  keeps : ∀ i, (i < 9995 ∨ 9999 < i) → (i < 51000 ∨ 53000 ≤ i) →
    (i < 60000 ∨ 64096 ≤ i) → Keeps t u es i

variable {s t u v w : St} {es fs : List Event} {a : Parts}

private theorem Stable.packet {dst src : Nat} {bs : Bytes} (p : Packet t u es dst src bs)
    (slot : 51000 ≤ dst ∧ dst ≤ 52000) : Stable t u es :=
  ⟨fun r _ _ => congrFun p.regs r, fun i off away _ => p.keeps i off (by omega)⟩

private theorem Stable.prepared (p : Prepared t u) : Stable t u [] :=
  ⟨p.regs, fun i _ _ off => .silent (p.frame i off)⟩

private theorem Stable.trans (left : Stable t u es) (right : Stable u v fs) :
    Stable t v (es ++ fs) :=
  ⟨fun r p path => (right.regs r p path).trans (left.regs r p path),
   fun i slot buf scratch => (left.keeps i slot buf scratch).trans (right.keeps i slot buf scratch)⟩

private theorem head_exact {m : Mem} {n : Nat} {bs : Bytes} (words : Through m n bs)
    (nonempty : bs ≠ []) :
    bs.head? = some (m n).toUInt8 ∧ (m n = 46 ↔ bs.head? = some 46) := by
  cases bs with
  | nil => contradiction
  | cons b rest =>
    rw [Through] at words
    simp [words.1, Nat.toUInt8, show b.toNat = 46 ↔ b = 46 from UInt8.toNat_inj (b := 46)]

private theorem Split.packed (h : Split s t a)
    (good : pathname s.mem (s.regs R.path) (s.regs R.mode) = some a)
    (stable : Stable t u es)
    (input : s.regs R.mode ≤ 2 → bytes u.mem 51000 (a.raw.length + 1) = a.raw ++ [0])
    (parent : 2 < s.regs R.mode → bytes u.mem 51000 (a.parent.length + 1) = a.parent ++ [0])
    (base : 2 < s.regs R.mode → bytes u.mem 52000 (a.name.length + 1) = a.name ++ [0]) :
    Packed s u a := by
  have ok := HostPath.pathname_exact.mp good
  obtain ⟨low, high⟩ := h.name_bounds ok.window
  have name := stable.regs R.name (by decide) (by decide)
  have words : Through u.mem (u.regs R.name) a.name := by
    have original := h.suffix ok.words ok.window
    rw [HostPath.through_exact] at original ⊢
    rw [name]
    refine ⟨original.1, Eq.trans (cells_eq ?_) original.2⟩
    intro i _
    exact (stable.keeps _ (by omega) (by omega) (by omega)).frame
  obtain ⟨head, dot⟩ := head_exact words ok.legal.1
  exact ⟨name.trans h.name, name.symm ▸ low, name.symm ▸ high, head, dot, input, parent, base, words⟩

private theorem Split.post (h : Split s t a)
    (good : pathname s.mem (s.regs R.path) (s.regs R.mode) = some a)
    (stable : Stable t u es) (result : Packed s u a) : Post s u es := by
  refine ⟨(stable.regs _ (by decide) (by decide)).trans h.mode,
    (stable.regs _ (by decide) (by decide)).trans h.size,
    (stable.regs _ (by decide) (by decide)).trans h.width,
    (stable.regs _ (by decide) (by decide)).trans h.data,
    (stable.keeps 50007 (by decide) (by decide) (by decide)).frame.trans h.diag, ?_, ?_⟩
  · intro i slot diag buf scratch
    exact (Keeps.silent (h.frame i diag scratch)).trans (stable.keeps i slot buf scratch)
  · intro b eq
    cases Option.some.inj (good.symm.trans eq)
    exact result

private theorem basename_kept
    (name : Packet t u es 52000 (s.regs R.path + a.dir.length) a.name)
    (prep : Prepared u v) (last : Packet v w fs 51000 60000 a.parent)
    (bound : a.name.length ≤ 255) : bytes w.mem 52000 (a.name.length + 1) = a.name ++ [0] := by
  refine (bytes_eq ?_).trans name.stored
  intro i hi
  exact (last.keeps _ (by omega) (by omega)).frame.trans (prep.frame _ (by omega))

/-- Rejection halts without an event. For an accepted read request the code
packs the full path. For an accepted write request it packs the basename
first, then the parent. Neither outcome claims that a later syscall succeeds. -/
theorem run (s : St) :
    ∃ t es, Run B.pathname s (target s) t es ∧ Records es (actions s) ∧ Post s t es := by
  obtain ⟨q, t, steps, checked⟩ := check s
  cases checked with
  | halt mark bad =>
    rw [target, bad, actions, bad]
    refine ⟨_, [], steps, .nil, mark.mode, mark.size, mark.width, mark.data, mark.diag, ?_, ?_⟩
    · exact fun i _ diag _ scratch => .silent (mark.frame i diag scratch)
    · intro a good; rw [bad] at good; contradiction
  | @ok t a cut good =>
    rw [target, good, actions, good]
    change ∃ u es, Run B.pathname s B.dispatch u es ∧
      Records es (packs (s.regs R.path) (s.regs R.mode) a) ∧ Post s u es
    by_cases input : s.regs R.mode ≤ 2
    · rw [first, ite_eq_left input] at steps
      rw [packs, ite_eq_left input]
      obtain ⟨u, es, tail, pack⟩ := cut.input good
      have stable := Stable.packet pack (by decide)
      refine ⟨u, es, steps.trans tail, pack.records, cut.post good stable ?_⟩
      exact cut.packed good stable (fun _ => pack.stored) (by omega) (by omega)
    rw [first, ite_eq_right input] at steps
    rw [packs, ite_eq_right input]
    obtain ⟨u, es, save, name⟩ := cut.basename good
    obtain ⟨v, w, fs, tail, prep, last⟩ := cut.directory good input name
    have stable : Stable t w (es ++ fs) := (Stable.packet name (by decide)).trans
      ((Stable.prepared prep).trans (Stable.packet last (by decide)))
    refine ⟨w, es ++ fs, steps.trans (save.trans tail), name.records.append last.records,
      cut.post good stable ?_⟩
    exact cut.packed good stable (fun h => False.elim (input h)) (fun _ => last.stored)
      (fun _ => basename_kept name prep last (HostPath.pathname_exact.mp good).legal.2.1)

end FormLang.Stage2.HostedFile.Path
