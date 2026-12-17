import FormLang.Stage2.HostedFileEgress

/-!
# Readback from the issued ELF path

The `Ready` frame only applies to a reached `pread64`. Recover the source
from that frame and the actual command-5 execution, including the cleared
endpoint. The mapped right-hand words are still independent observations.
-/
namespace FormLang.Stage2.HostedFile.Egress
open Artifact (Bytes)
open LinuxMetadata (Plan Opened Opening StageTrace)
open ProofGate.Egress (Output Issued)

variable {bs seed : Bytes} {p : Plan} {m : Nat → Nat} {n : Nat}
  {j : Output} {r : HostFile.Request} {s : HostPath.Parts} {after : Bool × HostPath.Files}
  {w : WriteReplies}

private theorem unpack_words (bs : Bytes) (n : Nat) :
    HostPacking.unpack 8 bs n =
      (List.range n).map fun i => HostPacking.value ((bs.drop (8*i)).take 8) := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih =>
    rw [HostPacking.unpack, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, List.drop_drop, Nat.mul_succ, Nat.add_comm 8,
      Nat.mul_zero, List.drop_zero]

theorem source_of_padded (pad : p.left.Padded p.r.x (bs.length/8) bs) : Source p bs := by
  have words := (HostPacking.unpack_pack pad).symm
  rw [LinuxFile.Window.words, List.length_map, List.length_range, unpack_words] at words
  exact fun i hi => List.map_inj_left.mp words i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem source_stage {a : Opened p} {x y : LinuxMetadata.Cursor} {g : ProofGate.Buffer}
    {o : HostFile.Write} {we pe : Option (Fin 4095)} {ok : Bool}
    (os : g.Service x.x x a y bs.length o we pe)
    (pad : p.packed.Padded a.start.x (bs.length/8) bs) (room : bs.length/8 < 2000000)
    (trace : StageTrace a y .regular bs.length (bs.length/8) ok)
    (full : p.w.x.r 0 = bs.length) (checked : p.attributes a.toHandles .regular bs.length) :
    Source p bs := by
  have obs := a.observed o os.stat
  have valid : LinuxFile.metadata (a.observe o) .regular bs.length = true := by
    obtain ⟨wr,step,more⟩ := trace
    have passed := ((LinuxFile.Ran.outcome step a.start.hit p.w.hit).passes_iff
      .write a.fd bs.length).mpr full
    rw [ite_eq_left passed] at more
    obtain ⟨_,check,_⟩ := more
    rw [← check.exact obs]
    exact check.attributes.mpr checked
  obtain ⟨reach,finish⟩ := trace.reached obs full valid
  have stable := (os.read reach ok finish).source os.pack reach room
  have prep := p.packed.words_frame (x := a.start.x)
    (y := LinuxFile.prepare a.start.frame a.start.x .write a.fd bs.length)
    room fun _ off => LinuxFile.prepare_frame off _ _ _ _
  apply source_of_padded
  rw [LinuxFile.Window.Padded, stable, prep]
  exact pad

/-- If raw packets reach the comparison, the physical source window
still holds the very candidate supplied to this invocation. Neither the
return count of `pread64` nor the comparison result is assumed. -/
theorem sourceAtRead (cand : HostFile.candidate m n = some bs) (ready : j.Ready seed m bs)
    (run : Issued j seed m bs r s after) : SourceAtRead j.packets bs := by
  have access := ready s run.scanned
  obtain ⟨v,reached,exec,_,_⟩ := run.service
  change SourceAtRead (j.plan seed m s) bs
  intro d opened full checked
  have seen := exec.trace.1.exact.trans opened
  cases reached with
  | none => contradiction
  | some pair =>
    obtain ⟨a,y⟩ := pair
    have first : Opening v (j.plan seed m s) .regular (some a) := exec.trace.1
    have late : StageTrace a y .regular bs.length (bs.length/8) after.1 := exec.trace.2
    have eq : a.toHandles = d := Option.some.inj seen
    subst d
    have room := (ProofGate.candidate_span cand).2.2.2.2
    have service := (access.calls v exec.data a y first _ late).service access.gap room
    have packed := (ProofGate.Egress.scratch cand access.scratch exec.data).1
    exact source_stage service (service.pack.from_cursor access.scratch.same packed first)
      room late full checked

theorem Packets.issued_ready (h : Packets j.packets bs w) (cand : HostFile.candidate m n = some bs)
    (ready : j.Ready seed m bs) (run : Issued j seed m bs r s after) :
    Write.Admit 3 bs w ↔ after.1 = true :=
  (h.admit_iff_atRead (sourceAtRead cand ready run)).trans run.raw.symm

end FormLang.Stage2.HostedFile.Egress
