import FormLang.Stage2.NativePublication

/-! Refinement of the ELF extraction and single-file commit algorithms in
`scripts/native-build.py` and `scripts/native-artifact.py`, not a semantics
of Python. We trust that a successful `pmemsave` reads the specified stopped
RAM cells at GP + 8*i in little-endian order, the private source is stable,
and the recorded syscall results are faithful. Transport failures (including
monitor, dump, private file and source read errors) abort before commit.

We assume a trusted parent, no concurrent mutation, a distinct fresh sibling,
coherent regular-file size/readback and unambiguous atomic local rename. Only
the destination entry is observed. Stage cleanup cannot affect that entry,
and parent release cannot undo rename. No guarantee about leaks, metadata,
crash durability, asynchronous exceptions or the caller's eventual exit code.
-/
namespace FormLang.Stage2.NativeFileProtocol
open Isa SelfHost Backend.Rv64 NativeBootstrap NativePublication
open Artifact (Bytes)

private def value : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * value bs

private theorem value_le (n w : Nat) (bound : w < 256^n) : value (le w n) = w := by
  induction n generalizing w with
  | zero => simp [le, value]; omega
  | succ n ih =>
    have tail : le w (n+1) = (w % 256).toUInt8 :: le (w >>> 8) n := by
      simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero,
        Nat.shiftRight_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Nat.mul_succ, Nat.add_comm (8*i), Nat.shiftRight_add]
    have smaller : w >>> 8 < 256^n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by decide)]
      exact Nat.pow_succ 256 n ▸ bound
    rw [tail, value, ih _ smaller, Nat.shiftRight_eq_div_pow]
    simp only [UInt8.toNat_ofNat', Nat.mod_mod]
    exact Nat.mod_add_div w 256

/-- `struct.iter_unpack('<Q', ...)`, rejecting a partial final cell. -/
def unpack : Bytes → Option (List Nat)
  | [] => some []
  | a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    (unpack rest).map (value [a,b,c,d,e,f,g,h] :: ·)
  | _ => none

private theorem unpack_cons (w : Nat) (bs : Bytes) (bound : w < 2^64) :
    unpack (le w 8 ++ bs) = (unpack bs).map (w :: ·) := by
  change (unpack bs).map (value (le w 8) :: ·) = _
  rw [value_le _ _ bound]

theorem unpack_cells (ws : List Nat) (bound : ∀ w ∈ ws, w < 2^64) :
    unpack (ws.flatMap (le · 8)) = some ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.forall_mem_cons] at bound
    rw [List.flatMap_cons, unpack_cons _ _ bound.1, ih bound.2]; rfl

/-- Checked `<I` packing, one cell at a time. -/
def join32 : List Nat → Option Bytes
  | [] => some []
  | w :: rest => if w < 2^32 then (join32 rest).map (le w 4 ++ ·) else none

theorem join32_exact (ws : List Nat) : join32 ws = Artifact.packElf ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [join32, ih]
    by_cases h : w < 2^32 <;> simp [Artifact.packElf, h, words32]

/-- Successful extraction at cell addresses relative to GP. -/
def dump (m : Nat → Nat) (base n : Nat) : Bytes :=
  ((List.range n).map fun i => m (base+i)).flatMap (le · 8)

def cursor (m : Nat → Nat) (base : Nat) : Option Nat :=
  match unpack (dump m (base-1) 1) with
  | some [w] => some w
  | _ => none

private theorem cursor_eq (m : Nat → Nat) (base : Nat) (bound : m (base-1) < 2^64) :
    cursor m base = some (m (base-1)) := by
  have h : dump m (base-1) 1 = [m (base-1)].flatMap (le · 8) := rfl
  rw [cursor, h, unpack_cells _ (by simpa using bound)]

/-- Python subtraction is signed. In particular a zero Form cursor is not
an empty program. The constants here are the adapter's literal offsets. -/
def extract (m : Nat → Nat) (size : Nat) : Option Bytes := do
  let form ← cursor m 0x200000
  let span := (form : Int) - 0x200000
  if 0 ≤ span ∧ span ≤ 4 * (size : Int) ∧ span % 4 = 0 then
    let elf ← cursor m 0x500000
    let n := (elf : Int) - 0x500000
    if 0x1400 < n ∧ n ≤ 0x1400 + 0xec000 / 4 then
      let cells ← unpack (dump m 0x500000 n.toNat)
      join32 cells
    else none
  else none

/-- Only cells that can be requested must be unsigned 64-bit values. -/
abbrev Unsigned (m : Nat → Nat) :=
  m LENW < 2^64 ∧ m (NativeElf.base-1) < 2^64 ∧
    ∀ i < 0x1400 + 0xec000 / 4, m (NativeElf.base+i) < 2^64

theorem extract_refines {m : Nat → Nat} (u : Unsigned m) (size : Nat) :
    extract m size = if formOK m size ∧ elfOK m then Artifact.packElf (words m) else none := by
  have form : (0 ≤ (m LENW : Int) - 0x200000 ∧ (m LENW : Int) - 0x200000 ≤ 4 * (size : Int) ∧
      ((m LENW : Int) - 0x200000) % 4 = 0) ↔ formOK m size := by
    unfold formOK OUT; omega
  have elf : (0x1400 < (m (NativeElf.base-1) : Int) - 0x500000 ∧
      (m (NativeElf.base-1) : Int) - 0x500000 ≤ 0x1400 + 0xec000 / 4) ↔ elfOK m := by
    unfold elfOK
    rw [show NativeElf.payload = 0x501400 from rfl, NativeElf.maxWords]; omega
  have len : ((m (NativeElf.base-1) : Int) - 0x500000).toNat = count m := by
    unfold count NativeElf.base; omega
  have fc : cursor m 0x200000 = some (m LENW) := cursor_eq m _ u.1
  have ec : cursor m 0x500000 = some (m (NativeElf.base-1)) := cursor_eq m _ u.2.1
  simp only [extract, fc, ec, Option.bind_eq_bind, Option.bind_some, form, elf, len]
  by_cases f : formOK m size
  · by_cases e : elfOK m
    · have bound : ∀ w ∈ words m, w < 2^64 := by
        intro w hw
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
        apply u.2.2
        rw [List.mem_range, count] at hi
        have stop := e.2
        rw [show NativeElf.payload = NativeElf.base + 0x1400 from rfl, NativeElf.maxWords] at stop
        omega
      rw [ite_eq_left f, ite_eq_left e, ite_eq_left ⟨f,e⟩]
      change (unpack ((words m).flatMap (le · 8))).bind join32 = _
      rw [unpack_cells _ bound, Option.bind_some, join32_exact]
    · simp [e]
  · simp [f]

/-- First character of the generated sibling is different even for an absent
or hidden destination. No property of the random suffix is needed here. -/
theorem sibling_ne (name suffix : List Char) :
    (if name.head? = some '.' then "artifact-".toList else ".artifact-".toList) ++ suffix ≠ name := by
  intro eq
  have h := congrArg List.head? eq
  split at h
  · rename_i dot; rw [dot] at h; exact (by decide : some 'a' ≠ some '.') h
  · rename_i notDot; exact notDot h.symm

abbrev Identity := Nat × Nat

/-- Observations of a descriptor and two directory entries. `none` for the
whole record below denotes an exception anywhere before rename (including
setup, exclusive create, write, fsync, pread, close and identity lookup).
A short but successful pread returns a prefix of the contents of that inode.
Fields for operations not reached on an early return are immaterial. -/
structure Stage where
  prior : Option Identity
  created : Identity
  written : Nat
  contents : Bytes
  readLimit : Nat
  siblingAfter : Option Identity
  targetAfter : Option Identity

/-- A plan is either abort or one rename of the actual staged inode, never a
write to the original file. The source is read with a one-byte overrun probe. -/
def plan (source : Option Bytes) (expected : Nat) (obs : Option Stage) : Option Bytes := do
  let file ← source
  let data := file.take (expected+1)
  if data.length ≠ expected then none else
    let s ← obs
    if s.written ≠ data.length then none else
    if s.contents.length ≠ data.length ∨ s.contents.take (min data.length s.readLimit) ≠ data then none else
    if some s.created ≠ s.siblingAfter ∨ s.prior ≠ s.targetAfter then none else
    some s.contents

/-- Abstract a short read, failed size check, short write or rejected identity
as failure. A full but corrupt read remains visible to the equality guard. -/
def stage (obs : Option Stage) (n : Nat) : Option Bytes := do
  let s ← obs
  if s.written = n ∧ s.contents.length = n ∧ n ≤ s.readLimit ∧
      some s.created = s.siblingAfter ∧ s.prior = s.targetAfter then some s.contents else none

private theorem readback (s : Stage) (data : Bytes) (size : s.contents.length = data.length) :
    s.contents.take (min data.length s.readLimit) = data ↔
      data.length ≤ s.readLimit ∧ s.contents = data := by
  by_cases full : data.length ≤ s.readLimit
  · rw [Nat.min_eq_left full, List.take_of_length_le (Nat.le_of_eq size)]; simp [full]
  · have short : s.contents.take (min data.length s.readLimit) ≠ data := by
      intro eq
      have h := congrArg List.length eq
      rw [List.length_take] at h; omega
    simp [short, full]

private theorem validated (data : Bytes) (obs : Option Stage) :
    plan (some data) data.length obs =
      if stage obs data.length = some data then some data else none := by
  cases obs with
  | none => simp [plan, stage]
  | some s =>
    simp only [plan, stage, Option.bind_eq_bind, Option.bind_some,
      List.take_of_length_le (Nat.le_succ data.length), ne_eq]
    by_cases h : s.contents.length = data.length
    · have := readback s data h
      grind
    · simp [h]

private theorem plan_exact (source : Option Bytes) (n : Nat) (obs : Option Stage) :
    plan source n obs = match source with
      | none => none
      | some data => if data.length = n ∧ stage obs n = some data then some data else none := by
  cases source with
  | none => rfl
  | some data =>
    by_cases size : data.length = n
    · subst n; simpa using validated data obs
    · have reject : min (n+1) data.length ≠ n := by omega
      simp [plan, reject, size]

/-- `renameOK` describes the sole possible commit point, not the exit status
of the invoking process. An unattempted rename has no observable result. -/
def publish (prior source : Option Bytes) (expected : Nat) (obs : Option Stage) (renameOK : Bool) :=
  match plan source expected obs with
  | none => (false, prior)
  | some staged => if renameOK then (true, some staged) else (false, prior)

theorem publish_refines (prior source : Option Bytes) (n : Nat) (obs : Option Stage) (r : Bool) :
    publish prior source n obs r = Artifact.publish prior source (stage obs n) n r := by
  rw [publish, plan_exact]
  cases source with
  | none => rfl
  | some data =>
    cases stage obs n with
    | none => simp [Artifact.publish]
    | some tmp =>
      by_cases eq : tmp = data
      · subst tmp; by_cases h : data.length = n <;> simp [Artifact.publish, h]
      · simp [Artifact.publish, eq]

/-- The bootstrap caller always passes a natural byte count. For the standalone
CLI, no count means a full read and a negative count rejects before I/O. -/
def standalone (prior source : Option Bytes) (expected : Option Int) (obs : Option Stage)
    (r : Bool) :=
  match expected with
  | some n => if n < 0 then (false, prior) else publish prior source n.toNat obs r
  | none => publish prior source ((source.map List.length).getD 0) obs r

theorem standalone_refines (prior source : Option Bytes) (expected : Option Int)
    (obs : Option Stage) (r : Bool) :
    let n := expected.getD ((source.map List.length).getD 0 : Nat)
    standalone prior source expected obs r =
      Artifact.publish prior (if n < 0 then none else source) (stage obs n.toNat) n.toNat r := by
  cases expected with
  | none => simp [standalone, publish_refines, Int.not_lt_of_ge (Int.natCast_nonneg _)]
  | some n => by_cases neg : n < 0 <;> simp [standalone, neg, publish_refines, Artifact.publish]

/-- Includes failure before opening the private source. Successful transport
passes the actual packed length to the publisher, not a reference size. -/
def run (m : Nat → Nat) (size : Nat) (prior : Option Bytes) (transportOK : Bool)
    (obs : Option Stage) (r : Bool) :=
  match extract m size with
  | none => (false, prior)
  | some bytes => publish prior (if transportOK then some bytes else none) bytes.length obs r

theorem run_refines {m : Nat → Nat} (u : Unsigned m) (size : Nat) (prior : Option Bytes)
    (transportOK : Bool) (obs : Option Stage) (r : Bool) :
    run m size prior transportOK obs r = NativePublication.finish m size prior
      (if transportOK then stage obs (4 * count m) else none) r := by
  rw [run, extract_refines u, NativePublication.finish]
  by_cases valid : formOK m size ∧ elfOK m
  · rw [ite_eq_left valid, ite_eq_left valid]
    cases packed : Artifact.packElf (words m) with
    | none => rfl
    | some bytes =>
      have eq : bytes = output m := ((Artifact.packElf_exact _ _).mp packed).2
      subst bytes
      simp only [publish_refines, output_length]
      cases transportOK <;> rfl
  · rw [ite_eq_right valid, ite_eq_right valid]

theorem run_preserve {m : Nat → Nat} (u : Unsigned m) (size : Nat) (prior : Option Bytes)
    (transportOK : Bool) (obs : Option Stage) (r : Bool) :
    (run m size prior transportOK obs r).1 = false →
      (run m size prior transportOK obs r).2 = prior := by
  rw [run_refines u]
  exact NativePublication.preserve _ _ _ _ _

end FormLang.Stage2.NativeFileProtocol
