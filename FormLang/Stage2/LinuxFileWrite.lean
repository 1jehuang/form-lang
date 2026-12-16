import FormLang.Stage2.LinuxFileRead

/-! The stage write, offset-zero pread64, inclusive word comparison and
close. As in `HostFile`, metadata, directory observations and effects of
rename are external. There is a cut in execution for fchmod/fsync/fstat.
Neither a successful write nor the stat size implies that the staged bytes
are right. `StageOS` requires a faithful count, stability of the private
source, and a prefix of the *independent* staged contents. -/
namespace FormLang.Stage2.LinuxFile
open Backend.X64 LinuxPort
open Artifact (Bytes)

def readback (o : HostFile.Write) (size : Nat) : Bytes :=
  o.stage.contents.take (min size o.stage.readLimit)

/-- The `pread64` result, assuming a stable regular descriptor. Only the
bytes after the *requested* length must remain zero. For a short read, the
unwritten gap before that boundary is arbitrary. -/
structure PreadOS (o : HostFile.Write) (size last : Nat) (err : Option (Fin 4095))
    (r c : Reply) (right : Window r.frame 12000000) : Prop where
  count : r.x.r 0 = returned err (readback o size).length
  copied : err = none → (right.octets r.x last).take (readback o size).length = readback o size
  tail : err = none → (right.octets r.x last).drop size = List.replicate (8 - size % 8) 0
  fits : err = none → ∀ v ∈ right.words r.x last, v < 2^64
  closed : (c.x.r 0 == 0) = o.closed

def preadResult {g} (h fd size last : Nat) (u z : XSt)
    (left : Window g 10000000) (right : Window g 12000000) : Bool :=
  passes g u .pread fd size && scan left right u last && passes h z .close fd size

/-- The source tests at lines 340 through 349 use the actual returned
memory. No comparison fact about that memory or the files is assumed. -/
theorem pread_refines {f} {x : XSt} {fd src o r c u z data width s err left right}
    (entry : Hit f false x.m) (steps : WithClose f x .pread fd src.length r c u z)
    (span : HostPacking.measure data src.length width = some s)
    (os : PreadOS o src.length s.last err r c right) (kept : left.Padded r.x s.last src) :
    preadResult c.frame fd src.length s.last u z left right = true ↔
      err = none ∧ (readback o src.length).length = src.length ∧
      HostPacking.compare src (readback o src.length) ∧ o.closed := by
  obtain ⟨rd, cl⟩ := steps.outcomes entry
  have room := (HostPacking.measure_room span).2
  have count := rd.count_iff (HostPacking.measure_exact.mp span).1 os.count .pread rfl fd
  have closed : passes c.frame z .close fd src.length = o.closed := by
    rw [passes, cl.result, expected, Value.eval, os.closed]
  simp only [preadResult, Bool.and_eq_true, count, closed, and_assoc]
  refine and_congr_right fun ok => and_congr_right fun full => and_congr_left' ?_
  have a : left.Padded u s.last src := by
    rw [Window.Padded, left.words_return room rd]; exact kept
  have b : right.Padded u s.last (readback o src.length) := by
    rw [Window.Padded, right.words_return room rd]
    apply Window.padded_of_copy (os.fits ok) (os.copied ok)
    rw [full]; exact os.tail ok
  rw [scan_exact a b full.symm, HostPacking.compare_exact full.symm]

/-- Observations of the calls in the gap between `write` and `pread64`. -/
def metadata (o : HostFile.Write) (mode : HostFile.Mode) (size : Nat) : Bool :=
  o.chmodOK && o.syncOK && o.descriptorAfter == o.stage.created &&
    o.stage.contents.length == size && o.modeAfter == mode.expected

def entries (o : HostFile.Write) : Bool :=
  o.stage.siblingAfter == some o.stage.created && o.stage.targetAfter == o.stage.prior

private theorem verify_parts (src : Bytes) (o : HostFile.Write) (mode : HostFile.Mode) :
    HostFile.verify src o mode = true ↔ o.stage.written = src.length ∧
      metadata o mode src.length ∧ (readback o src.length).length = src.length ∧
      HostPacking.compare src (readback o src.length) ∧ o.closed ∧ entries o := by
  simp only [HostFile.verify, metadata, entries, readback, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- `x` is before write preparation, `y` after the intervening metadata
calls. Replies and mappings can all differ. Unreached snapshots need no
execution trace or data contract. -/
structure StagePorts where
  fd : Nat
  f : Nat
  x : XSt
  entry : Hit f false x.m
  g : Nat
  y : XSt
  next : Hit g false y.m
  w : Reply
  r : Reply
  c : Reply
  packed : Window f 10000000
  left : Window r.frame 10000000
  right : Window r.frame 12000000

/-- Failed guards branch directly to `abort_stage`, not to pread. A failed
close after a good comparison branches to cleanup without retrying. -/
def StagePorts.Trace (p : StagePorts) (o : HostFile.Write) (mode : HostFile.Mode)
    (size last : Nat) (ok : Bool) : Prop :=
  ∃ u, Ran p.f p.x .write p.fd size p.w.x u ∧
    if passes p.w.frame u .write p.fd size then
      if metadata o mode size then
        ∃ v z, WithClose p.g p.y .pread p.fd size p.r p.c v z ∧
          ok = (preadResult p.c.frame p.fd size last v z p.left p.right && entries o)
      else (∃ z, Ran p.g p.y .close p.fd size p.c.x z) ∧ ok = false
    else (∃ z, Ran p.w.frame u .close p.fd size p.c.x z) ∧ ok = false

/-- Every choice of returning replies admits the corresponding branch. -/
theorem StagePorts.run (p : StagePorts) (o mode size last) : ∃ ok, p.Trace o mode size last ok := by
  obtain ⟨u, wr, post⟩ := LinuxFile.run p.entry p.w.hit .write p.fd size
  by_cases full : passes p.w.frame u .write p.fd size = true
  · by_cases valid : metadata o mode size = true
    · obtain ⟨v, z, rd⟩ := run_close p.next .pread p.fd size p.r p.c
      refine ⟨preadResult p.c.frame p.fd size last v z p.left p.right && entries o, u, wr, ?_⟩
      rw [ite_eq_left full, ite_eq_left valid]
      exact ⟨v, z, rd, rfl⟩
    · obtain ⟨z, cl, _⟩ := LinuxFile.run p.next p.c.hit .close p.fd size
      refine ⟨false, u, wr, ?_⟩
      rw [ite_eq_left full, ite_eq_right valid]
      exact ⟨⟨z, cl⟩, rfl⟩
  · obtain ⟨z, cl, _⟩ := LinuxFile.run post.ready.read p.c.hit .close p.fd size
    refine ⟨false, u, wr, ?_⟩
    rw [ite_eq_right full]
    exact ⟨⟨z, cl⟩, rfl⟩

/-- No relationship between the write count and the staged contents is
assumed. The readback contract is required only if its site is reached. -/
structure StageOS (p : StagePorts) (o : HostFile.Write) (mode : HostFile.Mode)
    (size last : Nat) (writeErr preadErr : Option (Fin 4095)) : Prop where
  count : p.w.x.r 0 = returned writeErr o.stage.written
  later : writeErr = none → o.stage.written = size → metadata o mode size →
    PreadOS o size last preadErr p.r p.c p.right ∧
    p.left.words p.r.x last = p.packed.words (prepare p.f p.x .write p.fd size) last

/-- Both directions, including failed transport, wrong counts, wrong
metadata, bad readback, failed close and changed entries. The final bit
is not a premise of the OS contract. -/
theorem verify_refines {p : StagePorts} {o mode src data width s we pe ok}
    (span : HostPacking.measure data src.length width = some s)
    (packed : p.packed.Padded p.x s.last src)
    (os : StageOS p o mode src.length s.last we pe)
    (trace : p.Trace o mode src.length s.last ok) :
    ok = true ↔ we = none ∧ pe = none ∧ HostFile.verify src o mode := by
  obtain ⟨u, wr, branch⟩ := trace
  have out := wr.outcome p.entry p.w.hit
  have guard := out.count_iff (HostPacking.measure_exact.mp span).1 os.count .write rfl p.fd
  rw [verify_parts]
  split at branch
  · rename_i full
    obtain ⟨good, written⟩ := guard.mp full
    split at branch
    · rename_i valid
      obtain ⟨v, z, rd, rfl⟩ := branch
      obtain ⟨readOS, kept⟩ := os.later good written valid
      have stable : p.left.Padded p.r.x s.last src := by
        have prep := p.packed.words_frame (x := p.x) (y := prepare p.f p.x .write p.fd src.length)
          (HostPacking.measure_room span).2 fun _ other => prepare_frame other _ _ _ _
        rw [Window.Padded, kept, prep]; exact packed
      simp only [Bool.and_eq_true, pread_refines p.next rd span readOS stable,
        good, written, valid, true_and, and_assoc]
    · rename_i bad
      simp [branch.2, bad]
  · rename_i bad
    rw [guard] at bad
    exact iff_of_false (by simp [branch.2]) fun h => bad ⟨h.1, h.2.2.1⟩

/-- Destination-only projection under `HostFile`'s pinned-directory and
atomic rename assumptions. Collapse transport errors to `none` for this
projection only: a failed cleanup may still leave a sibling behind. -/
theorem publish_refines {p : StagePorts} {o mode src data width s we pe ok}
    (span : HostPacking.measure data src.length width = some s)
    (packed : p.packed.Padded p.x s.last src)
    (os : StageOS p o mode src.length s.last we pe)
    (trace : p.Trace o mode src.length s.last ok) (d : HostFile.Directory) (name suffix) :
    let obs := if we = none ∧ pe = none then some o else none
    let result := HostFile.publish d name suffix mode src obs
    (result.1 = true ↔ d (HostFile.sibling name suffix) = none ∧
      (mode = .exclusive → o.stage.prior = none ∧ d name = none) ∧ ok ∧ o.renameOK) ∧
    result.2 name = if result.1 then some src else d name := by
  let obs := if we = none ∧ pe = none then some o else none
  obtain ⟨success, target⟩ := HostFile.publish_exact d name suffix mode src obs
  refine ⟨success.trans ?_, target⟩
  rw [verify_refines span packed os trace, HostFile.verify_exact]
  by_cases good : we = none ∧ pe = none
  · simp only [obs, good.1, good.2, true_and, ite_true, Option.some.injEq, exists_eq_left',
      HostFile.Ready, and_assoc]
  · apply iff_of_false
    · rintro ⟨_, found, _⟩
      rw [show obs = none from ite_eq_right good] at found
      contradiction
    · rintro ⟨_, _, ⟨w, r, _⟩, _⟩
      exact good ⟨w, r⟩

end FormLang.Stage2.LinuxFile
