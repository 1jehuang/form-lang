import FormLang.Stage2.LinuxStartArgsLayout
import FormLang.Stage2.HostedDriverEntrySpec

/-! Slot 22 operand bridge. Driver path policy concerns the input strings,
not hypothetical words in a later state. The caller supplies the subsequent
resource copy and its frame (word 65 is envp). No service, execution of the
driver body or pre-parsed resource table is used. -/
namespace FormLang.Stage2.LinuxStart.Args
open Artifact (Bytes)
open ProofInbox (Root)
open ProofInbox.Metadata (Inputs)
open HostPath (Parts)
open HostedDriver (St Operand)

/-- User-facing policy for the ordinary two-positional-operand branch. -/
structure Paths (e : Inputs) (r : Root) (a : Parts) : Prop where
  follow : e.followRoot = true
  valid : r.Valid e.path
  src : e.path.head? ≠ some 45
  dst : a.raw.head? ≠ some 45
  short : a.raw.length < 4096
  separated : a.Separated
  legal : HostPath.Legal 3 a.name

variable {prog s : Bytes} {e : Inputs} {r : Root} {a : Parts} {m : Nat → Nat} {t : St}

private theorem operand {p : Nat} (words : HostPath.Through m p s) (lo : 100000 ≤ p)
    (hi : p + s.length < 200000) (nonempty : s ≠ []) (dash : s.head? ≠ some 45) :
    Operand m p := by
  cases s with
  | nil => contradiction
  | cons b tail =>
    rw [HostPath.Through] at words
    refine ⟨lo,by omega,fun z => words.2.1 ?_,fun d => dash ?_⟩
    · exact (UInt8.toNat_inj (b := 0)).mp (words.1.symm.trans z)
    · exact congrArg some ((UInt8.toNat_inj (b := 45)).mp (words.1.symm.trans d))

/-- Recover the very same words through the first NUL at the pointer that
will be *read by the driver*, not just at a compile-time predicted offset. -/
private theorem path {i : Nat} (slot : i = 2 ∨ i = 3) (words : HostPath.Through m (m i) s)
    (lo : 100000 ≤ m i) (hi : m i + s.length < 200000)
    (frame : ∀ j, j < 200000 → j ≠ 65 → t.mem j = m j) :
    HostPath.Through t.mem (t.mem i) s ∧ 100000 ≤ t.mem i ∧ t.mem i + s.length < 200000 := by
  rw [frame i (by omega) (by omega)]
  refine ⟨through_frame words ?_,lo,hi⟩
  intro j start stop
  unfold next at stop
  exact frame j (by omega) (by omega)

/-- Use after the resource initialization and driver launch. This transports
only the actual operand and control words used by `HostedDriver.Entry.Input`.
The resource region is independent of argv, including the extra sentinel. -/
theorem Layout.entry (h : Layout prog e.path a.raw m) (paths : Paths e r a)
    (frame : ∀ i, i < 200000 → i ≠ 65 → t.mem i = m i)
    (bounded : HostPort.Bounded t.mem)
    (text : SelfHost.At t.mem 300000 (HostedDriver.Table.codes ++ [0])) :
    HostedDriver.Entry.Input e r a t := by
  have fits := h.fits
  unfold endPos next at fits
  obtain ⟨source,sl,sh⟩ := path (.inl rfl) h.source (by rw [h.p2]; unfold next; omega)
    (by rw [h.p2]; unfold next; omega) frame
  obtain ⟨target,tl,th⟩ := path (.inr rfl) h.target (by rw [h.p3]; unfold next; omega)
    (by rw [h.p3]; unfold next; omega) frame
  have zero (i : Nat) (lo : 79 ≤ i) (hi : i < 2000) : t.mem i = 0 :=
    (frame i (by omega) (by omega)).trans (h.zero i (by unfold LinuxSeed.hostWords; omega)
      ⟨by omega,by omega,.inl (by omega)⟩)
  have src : e.path ≠ [] := by rw [paths.valid.raw]; simp [ProofInbox.suffix]
  have dst : a.raw ≠ [] := by simp [HostPath.Parts.raw,paths.legal.1]
  exact ⟨bounded,text,fun i lo hi => zero i (by omega) hi,
    fun i lo hi => zero i (by omega) (by omega),zero 79 (by decide) (by decide),paths.follow,
    (frame 0 (by decide) (by decide)).trans h.argc,operand source sl sh src paths.src,
    operand target tl th dst paths.dst,source,
    ⟨target,⟨tl,paths.short,by omega⟩,paths.separated,paths.legal⟩,paths.valid,sh,th⟩

end FormLang.Stage2.LinuxStart.Args
