import FormLang.Stage2.HostedFilePhases

/-!
# Slot 20: data cuts for publication

The first cut is before opening the parent. The second starts when the
new descriptor has passed `fstat`, and ends *before* either close. The
reply words include the entire private `pread` window, not just the byte
prefix requested. A dirty or mismatching padding word can reject a stage.
-/
namespace FormLang.Stage2.HostedFile.Data
open HostPort
open Artifact (Bytes)
open HostPath (cells)

def packed (s : St) : Option Bytes :=
  HostPacking.pack (s.regs R.width) (cells s.mem (s.regs R.data) (s.regs R.count))

def narrowTarget (s : St) : Cursor := if (packed s).isSome then B.directory else B.halt

def narrowActions (s : St) : List Action :=
  match packed s with
  | none => []
  | some bs => if s.regs R.count = 0 then [] else
      [.pack 10000000 (s.regs R.data) (s.regs R.count) (s.regs R.width) bs]

structure NarrowPost (s t : St) (es : List Event) : Prop where
  regs : ∀ i, i ≠ R.p → i ≠ R.q → t.regs i = s.regs i
  keeps : ∀ {i}, (i < 9995 ∨ 9999 < i) → (i < 10000000 ∨ 14000000 ≤ i) → Keeps s t es i
  zero : t.mem (12000000 + s.regs R.last) = 0
  content : ∀ bs, packed s = some bs → bytes t.mem 10000000 (s.regs R.size) = bs
  padded : ∀ bs, packed s = some bs → ∀ i ≤ s.regs R.last,
    t.mem (10000000+i) = HostPacking.paddedWord bs i

variable {s t : St} {es : List Event} {e : Event} {o : DataReplies}

theorem NarrowPost.frame (h : NarrowPost s t es) {i : Nat} (slots : i < 9995 ∨ 9999 < i)
    (away : i < 10000000 ∨ 14000000 ≤ i) : t.mem i = s.mem i := (h.keeps slots away).frame

theorem NarrowPost.before (h : NarrowPost s t es) {e : Event} (he : e ∈ es) {i : Nat}
    (slots : i < 9995 ∨ 9999 < i) (away : i < 10000000 ∨ 14000000 ≤ i) :
    e.before i = s.mem i := (h.keeps slots away).before e he

def wrote (s : St) (o : DataReplies) : Bool :=
  decide (o.write.rc = s.regs R.size ∧ o.chmod.rc = 0 ∧ o.sync.rc = 0)

def checked (s : St) (o : DataReplies) : Bool :=
  decide (o.after.regular = true ∧ o.after.fields.id = (s.mem 54000, s.mem 54001) ∧
    o.after.fields.size = s.regs R.size ∧ o.after.fields.mode = (writeMode (s.regs R.mode)).expected)

def same (s : St) (o : DataReplies) : Bool :=
  (List.range (s.regs R.last+1)).all fun i => s.mem (10000000+i) == o.pread.words (12000000+i)

def ok (s : St) (o : DataReplies) : Bool :=
  wrote s o && checked s o && (o.pread.rc == s.regs R.size) && same s o

def target (s : St) (o : DataReplies) : Cursor :=
  if ok s o then B.close_stage else B.abort_stage

def actions (s : St) (o : DataReplies) : List Action :=
  let fd := s.regs R.fd
  let size := s.regs R.size
  .io .write fd size o.write :: if o.write.rc = size then
    .meta (.chmod fd (writeMode (s.regs R.mode))) o.chmod :: if o.chmod.rc = 0 then
      .meta (.sync fd) o.sync :: if o.sync.rc = 0 then
        statActions (.descriptor fd) o.after ++
          if checked s o then [.io .pread fd size o.pread] else []
      else []
    else []
  else []

theorem same_iff : same s o = true ↔
    ∀ i ≤ s.regs R.last, s.mem (10000000+i) = o.pread.words (12000000+i) := by
  simp [same, List.all_eq_true, Nat.lt_succ_iff]

theorem ok_iff : ok s o = true ↔ wrote s o = true ∧ checked s o = true ∧
    o.pread.rc = s.regs R.size ∧ same s o = true := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- No padding assumption on the reply is needed in this direction. -/
theorem match_bytes (span : Measured s) (hit : same s o = true) :
    bytes o.pread.words 12000000 (s.regs R.size) = bytes s.mem 10000000 (s.regs R.size) := by
  have last : s.regs R.last = s.regs R.size / 8 := (HostPacking.measure_exact.mp span).2.2.2.2.2.2
  apply congrArg (List.take (s.regs R.size))
  apply congrArg (LinuxPack.wire 8)
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  exact (same_iff.mp hit i (by omega)).symm

/-- Conversely, if both buffers are padded representations, the actual
inclusive loop is equivalent to byte equality, even at length zero. -/
theorem same_padded {a b : Bytes} (last : s.regs R.last = a.length / 8)
    (len : a.length = b.length)
    (src : ∀ i ≤ s.regs R.last, s.mem (10000000+i) = HostPacking.paddedWord a i)
    (dst : ∀ i ≤ s.regs R.last, o.pread.words (12000000+i) = HostPacking.paddedWord b i) :
    same s o = true ↔ a = b := by
  rw [same_iff, ← HostPacking.compare_exact len, HostPacking.compare,
    HostPacking.compareThrough_exact, ← last]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [src i hi, dst i hi]

structure Post (s : St) (o : DataReplies) (t : St) (es : List Event) : Prop where
  mode : LinuxMetadata.number (writeMode (s.regs R.mode)) = s.regs R.mode
  regs : ∀ i, i ≠ R.p → i ≠ R.q → i ≠ R.state → i ≠ R.created →
    i ≠ R.stageDev → i ≠ R.stageIno → t.regs i = s.regs i
  created : t.regs R.created = 1
  stageDev : t.regs R.stageDev = s.mem 54000
  stageIno : t.regs R.stageIno = s.mem 54001
  state : t.regs R.state = if wrote s o then 5 else s.regs R.state
  error : t.mem 50007 = if wrote s o then 9 else 8
  keeps : ∀ {i}, (i < 9980 ∨ 9999 < i) → i ≠ 50007 → (i < 54000 ∨ 54017 < i) →
    i ≠ 55000 → (i < 12000000 ∨ 14000000 ≤ i) → Keeps s t es i
  matchBytes : ok s o = true →
    bytes o.pread.words 12000000 (s.regs R.size) = bytes s.mem 10000000 (s.regs R.size)
  /-- Input to every data command, including a short or failed `pread`.
  The readback reply can replace the entire window afterwards. -/
  readback : ∀ i, ∀ e ∈ es, e.before (12000000+i) = s.mem (12000000+i)

theorem Post.frame (h : Post s o t es) {i : Nat} (slots : i < 9980 ∨ 9999 < i)
    (err : i ≠ 50007) (stat : i < 54000 ∨ 54017 < i) (md : i ≠ 55000)
    (away : i < 12000000 ∨ 14000000 ≤ i) : t.mem i = s.mem i :=
  (h.keeps slots err stat md away).frame

theorem Post.before (h : Post s o t es) {e : Event} (he : e ∈ es) {i : Nat}
    (slots : i < 9980 ∨ 9999 < i) (err : i ≠ 50007) (stat : i < 54000 ∨ 54017 < i)
    (md : i ≠ 55000) (away : i < 12000000 ∨ 14000000 ≤ i) : e.before i = s.mem i :=
  (h.keeps slots err stat md away).before e he

end FormLang.Stage2.HostedFile.Data
