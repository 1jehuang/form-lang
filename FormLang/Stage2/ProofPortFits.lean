import FormLang.Stage2.ProofPortStage
import FormLang.Stage2.ProofVectorInstalled

/-! On both compilation branches the actual snapshots fit the translated
slot-21 writes. This is not an additional admissibility condition on the
source, checkpoint or receipt. -/
namespace FormLang.Stage2.ProofGate.Port
open HostPort (Window Entry Rel Mapped view)
open LinuxExec (State)
open ProofDriver (RAM write install wire)
open ProofJobs (Cells)
open TermQuote (Snapshot)
open ProofSource (Plan)

variable {w : Window} {x y : State} {p : Plan} {snap : Snapshot} {dirty h : RAM}

open Artifact (Bytes)
open Scalar (Host)
open NativeBootstrap (isaSnapshot)

variable {b : Host} {file : Bytes} {n : Nat} {files : Files} {cs : List Nat} {d : Vector.Batch}

private theorem suffix (cand : HostFile.candidate h n = some file) :
    Words ((NativePublication.words h).drop 5120) := by
  have small := (HostFile.candidate_exact.mp cand).2.2.1
  intro v mem
  exact Nat.lt_trans (small v (List.mem_of_mem_drop mem)) (by decide)

private theorem image_words {base count : Nat} {m : RAM}
    (small : ∀ i, i < 16777216 → m i < 2^64) (lo : base ≤ 9000000)
    (room : (ProofDriver.read m base count).length ≤ 524288) :
    Words (ProofDriver.read m base count) := by
  rw [ProofDriver.read_length] at room
  intro v mem
  obtain ⟨i,bound,rfl⟩ := List.mem_map.mp mem
  rw [List.mem_range] at bound
  exact small _ (by omega)

private theorem length (a : Prepared p snap dirty h) : snap.image.length ≤ 524288 := by
  rw [← a.same]; exact (ProofDriver.spans a.input.bounded).1

private theorem scalar {m : RAM} (jobs : Launched files cs m dirty p file h)
    (unsigned : ∀ i, i < 16777216 → m i < 2^64) : Fits (view p m) := by
  constructor
  · have len := length jobs.setup
    simp only [view,isaSnapshot] at len ⊢
    exact image_words (m := m) (base := SelfHost.OUT) (count := m LENW - SelfHost.OUT)
      unsigned (by decide) len
  · simp only [view]
    exact suffix jobs.candidate

theorem scalar_fits (jobs : b.jobs files cs y p file h) : Fits (view p (b.mem y)) :=
  scalar jobs (fun _ hi => b.window.word_lt (.ram hi) _)

private theorem vector {q : Plan} {m n : RAM} {sz : Nat}
    (cand : HostFile.candidate m sz = some file)
    (a : Prepared q ⟨SimdGuest.readRows n,q.source.program,ProofVector.raw m⟩ dirty h)
    (unsigned : ∀ i, i < 16777216 → n i < 2^64) :
    Fits ⟨SimdGuest.readRows n,q.source.program,ProofVector.raw m⟩ := by
  constructor
  · exact image_words (m := n) (base := 9000000) (count := n 524285) unsigned (by decide) (length a)
  · simp only [ProofVector.raw]
    exact suffix cand

theorem vector_fits (origin : Vector.Origin b w d) : Fits (d.snapshot w) := by
  let m := ProofVector.lowerRAM w (ProofVector.copy w d.simd)
  exact vector (q := d.plan) (n := m) origin.copied.candidate origin.prepared (fun _ hi => w.lowWord hi _)

end FormLang.Stage2.ProofGate.Port
