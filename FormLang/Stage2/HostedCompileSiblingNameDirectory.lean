import FormLang.Stage2.HostedCompileSiblingNameSpec

/-! The directory prefix is read through the actual `path` register up to
(but not including) `name`. This loop is top-tested, so a bare basename
requires no pathname loads or stores. -/
namespace FormLang.Stage2.HostedCompile.SiblingName
open SelfHost SelfHost.Stage1
open Artifact (codes)
open ProofInbox (Path Root cursor data suffix sibling)
open ProofDriver (RAM write)
open ProofJobs (Cells)
open ProofImports (File)

variable {s : St} {m : RAM} {p dst : Nat} {xs : Cells} {q : Path} {r : Root}
  {fs : List File} {name : Cells}

theorem through_at : HostPath.Through m p q ↔ 0 ∉ q ∧ At m p (codes q ++ [0]) := by
  rw [HostPath.through_exact]
  have eq : codes (q ++ [0]) = codes q ++ [0] := List.map_append
  rw [eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    rw [← h]
    exact ProofDriver.read_at
  · intro h
    have words := ProofDriver.read_eq h
    rw [List.length_append,List.length_singleton,codes,List.length_map] at words
    exact words

theorem Input.short (h : Input s q r fs name) :
    r.dir.length + name.length + suffix.length < 4096 := by
  have size := h.request.short
  rw [sibling,List.length_append,List.length_append,List.length_map,← Nat.add_assoc] at size
  exact size

/-- Pointer pair shared by the directory and literal loops. -/
def moving (s : St) (m : RAM) (p dst : Nat) : St :=
  setReg (setReg (serve s m) R.q dst) R.p p

theorem moving_self (s : St) : moving s s.mem (s.regs R.p) (s.regs R.q) = s := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases hp : i = R.p
  · subst i; rfl
  by_cases hq : i = R.q
  · subst i; rfl
  exact (ite_eq_right hp).trans (ite_eq_right hq)

theorem moving_p (s : St) (m : RAM) (p dst x : Nat) :
    setReg (moving s m p dst) R.p x = moving s m x dst := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases hp : i = R.p <;> simp [moving,setReg,HostPort.setReg,hp]

theorem moving_q (s : St) (m : RAM) (p dst x : Nat) :
    setReg (moving s m p dst) R.q x = moving s m p x := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases hq : i = R.q
  · subst i; rfl
  simp only [moving,setReg,HostPort.setReg,ite_eq_right hq]

private theorem advance (s : St) (m : RAM) (more : p < s.regs R.name)
    (hi : s.regs R.name < 10000000) (lo : 200000 ≤ dst) (room : dst < 204096) :
    Run B.directory (moving s m p dst) B.directory
      (moving s (Isa.upd m dst (m p)) (p+1) (dst+1)) [] := by
  have rd : p < 33554432 := by omega
  have off : dst ≠ 9999 := by omega
  have wr : dst < 33554432 := by omega
  have inc : p+1 < 2^64 := by omega
  have bump : dst+1 < 2^64 := by omega
  refine Run.no (decide_eq_false (Nat.ne_of_lt more)) trivial trivial ?_
  refine Run.store off trivial ⟨trivial,rd⟩ wr ?_
  refine Run.assign ⟨trivial,trivial,inc⟩ (Run.assign ⟨trivial,trivial,bump⟩ ?_)
  refine Run.jump (l := .directory) ?_
  change Run B.directory (setReg (setReg (moving s (Isa.upd m dst (m p)) p dst)
    R.p (p+1)) R.q (dst+1)) _ _ _
  rw [moving_p,moving_q]
  exact Run.refl

private theorem copyDir (words : At m p xs) (stop : p + xs.length = s.regs R.name)
    (hi : s.regs R.name < 10000000) (lo : 200000 ≤ dst) (room : dst + xs.length ≤ 204096)
    (apart : p + xs.length ≤ 200000 ∨ 204096 ≤ p) :
    Run B.directory (moving s m p dst) B.copy_name
      (moving s (write m dst xs) (s.regs R.name) (dst + xs.length)) [] := by
  induction xs generalizing p dst m with
  | nil =>
    have eq : p = s.regs R.name := stop
    subst p
    exact Run.yes (l := .copy_name) (decide_eq_true (rfl : s.regs R.name = s.regs R.name))
      trivial trivial Run.refl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp words
    rw [List.length_cons] at stop room apart ⊢
    have first := advance s m (show p < s.regs R.name by omega) hi lo (by omega)
    rw [head] at first
    apply Run.silentThen first
    rw [write,show dst + (xs.length + 1) = dst + 1 + xs.length by omega]
    exact ih (At_upd_out tail (by omega)) (by omega) (by omega) (by omega) (by omega)

def found (s : St) (r : Root) : St :=
  moving s (write (Isa.upd s.mem 75 26) 200000 (codes r.dir)) (s.regs R.name) (200000 + r.dir.length)

/-- The directory copy precedes every sibling check. Only the *root*
pathname must be in range at this point, not the new sibling path. -/
theorem directoryFrom (valid : r.Valid q) (placed : Entry.Placed s.mem (s.regs R.path) q)
    (away : Apart (s.regs R.path) q) (namePtr : s.regs R.name = s.regs R.path + r.dir.length) :
    Run B.request s B.copy_name (found s r) [] := by
  have root := (through_at.mp placed.words).2
  rw [valid.raw,codes,List.map_append,List.append_assoc] at root
  have lo := placed.low
  have words : At (Isa.upd s.mem 75 26) (s.regs R.path) (codes r.dir) :=
    At_upd_out (At_append.mp root).1 (.inl (by omega))
  have length : (codes r.dir).length = r.dir.length := List.length_map _
  have stop : s.regs R.path + (codes r.dir).length = s.regs R.name := by rw [length,namePtr]
  have span : r.dir.length ≤ q.length := by rw [valid.raw,List.length_append]; omega
  have hi := placed.high
  have apart := away.path
  have room := valid.short
  have path := copyDir words stop (by omega) (Nat.le_refl _) (by omega) (by omega)
  rw [length] at path
  exact Run.slot (Run.assign trivial (Run.assign trivial (Run.label path)))

theorem directory (h : Input s q r fs name) : Run B.request s B.copy_name (found s r) [] :=
  directoryFrom h.valid h.root h.rootApart h.namePtr

end FormLang.Stage2.HostedCompile.SiblingName
