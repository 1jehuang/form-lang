import FormLang.Stage2.LinuxMetadataCommit

/-! Publication from the command-four sites of `files.form`, from
`directory` through the terminal parent release. The model executes the
byte-level SYSCALL glue, not the Form caller, packing loops, kernel, CALL
or RET. Source-level branches use actual return slots, stat fields and
the inclusive scratch comparison. `stage_trace` removes the metadata and
entry cuts of LinuxFile.StagePorts.Trace. The final directory projection
uses HostFile's trusted pinned-directory, distinct-private-name and local
atomic rename semantics. No cleanup, durability or scheduling guarantee. -/
namespace FormLang.Stage2.LinuxMetadata
open LinuxFile (passes preadResult WithClose)
open HostFile (Mode Write Directory)
open Artifact (Bytes)

/-- Close exactly once on a rejected write or metadata check. -/
def Abort {p} (a : Opened p) (x : Cursor) (size : Nat) (success : Bool) : Prop :=
  ∃ z, Transfer x .close a.fd size p.c z ∧ Cleanup a z.next ∧ success = false

theorem abort_run {p} (a : Opened p) (x size) : Abort a x size false := by
  obtain ⟨c, cl⟩ := transfer x .close a.fd size p.c
  exact ⟨c, cl, cleanup_run .., rfl⟩

/-- A short pread or comparison mismatch closes on `abort_stage`. A full
matching pread closes at line 349, with no retry on failure. These close
fragments have the same stores and command. All failures reach cleanup. -/
def Finish {p} (a : Opened p) (y : Cursor) (mode : Mode) (size last : Nat) (success : Bool) : Prop :=
  ∃ v, ∃ z : Returned p.c, WithClose y.frame y.x .pread a.fd size p.r p.c v z.x ∧
    if preadResult p.c.frame a.fd size last v z.x p.left p.right then Commit a z.next mode success
    else Cleanup a z.next ∧ success = false

theorem finish_run {p} (a : Opened p) (y mode size last) : ∃ success, Finish a y mode size last success := by
  obtain ⟨v, z, pair⟩ := LinuxFile.run_close y.hit .pread a.fd size p.r p.c
  let c : Returned p.c := ⟨z, (pair.outcomes y.hit).2.ready⟩
  by_cases valid : preadResult p.c.frame a.fd size last v c.x p.left p.right = true
  · obtain ⟨ok, commit⟩ := commit_run a c.next mode
    exact ⟨ok, v, c, pair, by rw [ite_eq_left valid]; exact commit⟩
  · exact ⟨false, v, c, pair, by rw [ite_eq_right valid]; exact ⟨cleanup_run .., rfl⟩⟩

/-- The initial cursor is from the opening trace. `y` is an *output*:
there is no free entry state at the gap between write and pread64. -/
def StageTrace {p} (a : Opened p) (y : Cursor) (mode : Mode) (size last : Nat) (success : Bool) : Prop :=
  ∃ w, Transfer a.start .write a.fd size p.w w ∧
    if passes p.w.frame w.x .write a.fd size then
      ∃ checked, Check a w.next y mode size checked ∧
        if checked then Finish a y mode size last success else Abort a y size success
    else y = w.next ∧ Abort a w.next size success

theorem stage_run {p} (a : Opened p) (mode size last) :
    ∃ y success, StageTrace a y mode size last success := by
  obtain ⟨w, wr⟩ := transfer a.start .write a.fd size p.w
  by_cases full : passes p.w.frame w.x .write a.fd size = true
  · obtain ⟨y, checked, steps⟩ := check_run a w.next mode size
    cases checked with
    | true =>
      obtain ⟨ok, rest⟩ := finish_run a y mode size last
      refine ⟨y, ok, w, wr, ?_⟩
      rw [ite_eq_left full]
      exact ⟨true, steps, rest⟩
    | false =>
      refine ⟨y, false, w, wr, ?_⟩
      rw [ite_eq_left full]
      exact ⟨false, steps, abort_run ..⟩
  · refine ⟨w.next, false, w, wr, ?_⟩
    rw [ite_eq_right full]
    exact ⟨rfl, abort_run ..⟩

variable {p : Plan} {a : Opened p} {x y : Cursor} {mode : Mode} {size last : Nat}
  {success : Bool} {o : Write}

/-- Refine the *same* transfer states and syscall events, rather than
choosing a fresh StagePorts.run witness after inspecting the answer. No
write count, readback, close, metadata, entry or rename guard is assumed. -/
theorem stage_trace (os : Observed a o) (trace : StageTrace a y mode size last success) :
    ∃ ok, (a.ports y).Trace o mode size last ok ∧ (success = true ↔ ok ∧ o.renameOK) := by
  obtain ⟨w, wr, rest⟩ := trace
  split at rest
  · rename_i full
    obtain ⟨checked, steps, tail⟩ := rest
    rw [steps.exact os] at tail
    split at tail
    · rename_i valid
      obtain ⟨v, z, pair, endStep⟩ := tail
      let good := preadResult p.c.frame a.fd size last v z.x p.left p.right
      refine ⟨good && LinuxFile.entries o, ⟨w.x, wr, ?_⟩, ?_⟩
      · simp only [Opened.ports, ite_eq_left full, ite_eq_left valid]
        exact ⟨v, z.x, pair, rfl⟩
      · unfold good
        split at endStep
        · rename_i read
          rw [read, Bool.true_and, endStep.exact os]
        · rename_i bad
          simp [bad, endStep.2]
    · rename_i invalid
      obtain ⟨z, cl, _, failed⟩ := tail
      refine ⟨false, ⟨w.x, wr, ?_⟩, by simp [failed]⟩
      simp only [Opened.ports, ite_eq_left full, ite_eq_right invalid]
      exact ⟨⟨z.x, cl⟩, trivial⟩
  · rename_i short
    obtain ⟨_, z, cl, _, failed⟩ := rest
    refine ⟨false, ⟨w.x, wr, ?_⟩, by simp [failed]⟩
    simp only [Opened.ports, ite_eq_right short]
    exact ⟨⟨z.x, cl⟩, trivial⟩

/-- No setup trace is fabricated after a failed opening. -/
def Trace (x : Cursor) (p : Plan) (mode : Mode) (size last : Nat)
    (reached : Option (Opened p × Cursor)) (success : Bool) : Prop :=
  Opening x p mode (reached.map Prod.fst) ∧
    match reached with
    | none => success = false
    | some (a, y) => StageTrace a y mode size last success

theorem trace_run (x p mode size last) : ∃ reached success, Trace x p mode size last reached success := by
  obtain ⟨opened, first⟩ := opening_run x p mode
  cases opened with
  | none => exact ⟨none, false, first, rfl⟩
  | some a =>
    obtain ⟨y, success, tail⟩ := stage_run a mode size last
    exact ⟨some (a, y), success, first, tail⟩

variable {reached : Option (Opened p × Cursor)}

theorem Trace.open_failed (h : Trace x p mode size last reached success)
    (failure : p.handles mode = none) : reached = none ∧ success = false := by
  have eq := h.1.exact.trans failure
  cases reached with
  | none => exact ⟨rfl, h.2⟩
  | some pair => contradiction

variable {src : Bytes} {data width : Nat} {s : HostPacking.Span} {we pe : Option (Fin 4095)}

theorem stage_exact (span : HostPacking.measure data src.length width = some s)
    (packed : p.packed.Padded a.start.x s.last src) (obs : Observed a o)
    (os : LinuxFile.StageOS (a.ports y) o mode src.length s.last we pe)
    (trace : StageTrace a y mode src.length s.last success) :
    success = true ↔ we = none ∧ pe = none ∧ HostFile.verify src o mode ∧ o.renameOK := by
  obtain ⟨ok, trace, agree⟩ := stage_trace obs trace
  rw [agree, LinuxFile.verify_refines (p := a.ports y) span packed os trace, and_assoc, and_assoc]

/-- Directory semantics for the *reached* open. The O_EXCL descriptor can
only have been allocated for a fresh private name. A no-follow ENOENT for
the basename denotes true absence in this pinned parent. -/
structure Pinned (p : Plan) (d : Directory) (name suffix : List Char) : Prop where
  fresh : p.create.x.r 0 ≤ 2147483647 → d (HostFile.sibling name suffix) = none
  absent : p.prior.reply.x.r 0 = 18446744073709551614 → d name = none

variable {d : Directory} {name suffix : List Char}

theorem Opening.pinned (h : Opening x p mode (some a)) (pin : Pinned p d name suffix)
    (obs : Observed a o) : d (HostFile.sibling name suffix) = none ∧
      (mode = .exclusive → o.stage.prior = none ∧ d name = none) := by
  obtain ⟨_, _, old, exclusive, _, fd, valid, _⟩ := h.saved
  refine ⟨pin.fresh (fd ▸ valid), fun m => ?_⟩
  rw [exclusive m] at old
  exact ⟨obs.prior.trans (exclusive m), pin.absent ((lookup_absent ..).mp old)⟩

/-- Transport errors project to `none` *only* for destination observations.
A rejected run may have created a private sibling and failed to remove it. -/
def publication {p} (reached : Option (Opened p × Cursor)) (o : Write)
    (we pe : Option (Fin 4095)) : Option Write :=
  match reached with
  | none => none
  | some _ => if we = none ∧ pe = none then some o else none

/-- The destination projection on every terminal branch. In particular,
no OS observation about the data transfer is required on opening failure.
When reached, the OS may report any short counts, errors, permissions,
identities, staged contents, changed entries and rename result consistent
with the actual replies. Only the directory projection is asserted. -/
theorem publish_exact (span : HostPacking.measure data src.length width = some s)
    (trace : Trace x p mode src.length s.last reached success)
    (os : ∀ a y, reached = some (a, y) → Pinned p d name suffix ∧ Observed a o ∧
      p.packed.Padded a.start.x s.last src ∧ LinuxFile.StageOS (a.ports y) o mode src.length s.last we pe) :
    let result := HostFile.publish d name suffix mode src (publication reached o we pe)
    result.1 = success ∧ result.2 name = if success then some src else d name := by
  cases reached with
  | none =>
    have failed : success = false := trace.2
    rw [failed]; exact ⟨rfl, rfl⟩
  | some pair =>
    obtain ⟨a, y⟩ := pair
    obtain ⟨pin, obs, packed, service⟩ := os a y rfl
    have opened : Opening x p mode (some a) := trace.1
    obtain ⟨fresh, absent⟩ := opened.pinned pin obs
    obtain ⟨ok, steps, agree⟩ := stage_trace obs (show StageTrace a y mode src.length s.last success from trace.2)
    obtain ⟨accept, target⟩ :=
      LinuxFile.publish_refines (p := a.ports y) span packed service steps d name suffix
    rw [and_iff_right fresh, and_iff_right absent, ← agree] at accept
    have same := Bool.eq_iff_iff.mpr accept
    rw [same] at target
    exact ⟨same, target⟩

end FormLang.Stage2.LinuxMetadata
