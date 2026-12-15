import FormLang.Stage2.HostPacking
import FormLang.Stage2.NativeFileProtocol

/-! Single-file observations of bootstrap/files.form. Failed lookup, setup,
open, type check or transport can return none. On a regular descriptor the
reported size is the length of its stable contents and a read can deliver any
prefix up to the requested size. The directory uses exact sibling names in
one pinned parent. Rename is atomic and its result unambiguous. No claim
about machine implementation, asynchronous faults or crash durability. -/
namespace FormLang.Stage2.HostFile
open Artifact (Bytes)
open NativeFileProtocol (Identity Stage)

/-- Successful stat observations on a path and the descriptor opened from it.
The two identities and two lengths need not agree. -/
structure Read where
  entry : Identity
  descriptor : Identity
  size : Nat
  contents : Bytes
  limit : Nat
  closed : Bool

/-- The caller's output window is updated only after the close check. -/
def read (data maxSize width : Nat) (o : Read) : Option (List Nat) := do
  if maxSize > 8388608 ∨ o.size > maxSize then none else
  let span ← HostPacking.measure data o.size width
  if o.descriptor ≠ o.entry ∨ o.contents.length ≠ o.size then none else
  let buf := o.contents.take (min (o.size + 1) o.limit)
  if buf.length = o.size ∧ o.closed then some (HostPacking.unpack width buf span.count)
  else none

/-- No short read, changed descriptor, wrong length or failed close can
silently supply the compiler with an accepted prefix. -/
theorem read_exact {data maxSize width o cells} (ok : read data maxSize width o = some cells) :
    o.descriptor = o.entry ∧ o.contents.length = o.size ∧ o.size ≤ maxSize ∧
    o.size ≤ o.limit ∧ o.closed ∧ HostPacking.pack width cells = some o.contents := by
  unfold read at ok
  split at ok <;> try contradiction
  rename_i bounds
  obtain ⟨span, measure, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i stat
  simp at stat
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i status
  cases ok
  rw [List.length_take] at status
  have full : o.size ≤ o.limit := by omega
  rw [List.take_of_length_le (show o.contents.length ≤ min (o.size + 1) o.limit by omega)]
  obtain ⟨_, hw, _, _, _, len, _⟩ := HostPacking.measure_exact.mp measure
  exact ⟨stat.1, stat.2, by omega, full, status.2, HostPacking.pack_unpack hw (stat.2.trans len)⟩

/-- At the root path the host reads bytes, not Unicode code points. -/
theorem root_codes {o cells} (h : read 3500000 131072 1 o = some cells) :
    cells = Artifact.codes o.contents := by
  obtain ⟨_, _, _, _, _, packed⟩ := read_exact h
  obtain ⟨_, within, out⟩ := HostPacking.pack_exact.mp packed
  rw [out]
  clear h packed out
  induction cells with
  | nil => rfl
  | cons v vs ih =>
    rw [List.forall_mem_cons] at within
    have small : v < 256 := within.1
    change v :: vs = (v % 256).toUInt8.toNat :: Artifact.codes (vs.flatMap (Backend.Rv64.le · 1))
    rw [Nat.mod_eq_of_lt small, UInt8.toNat_ofNat', Nat.mod_eq_of_lt small, ← ih within.2]

abbrev Directory := List Char → Option Bytes

/-- Modes 3 and 4 replace a regular entry. Mode 5 only installs a new
entry. The literal stat checks include the file type bits. -/
inductive Mode where
  | regular | executable | exclusive
  deriving DecidableEq

def Mode.expected : Mode → Nat
  | .regular => 33152
  | .executable => 33216
  | .exclusive => 33188

/-- After a successful exclusive create, record the actual staged inode and
independent syscall outcomes. No equality of the staged and intended data
is required. A missing observation represents failure before staging. -/
structure Write where
  stage : Stage
  descriptorAfter : Identity
  chmodOK : Bool
  modeAfter : Nat
  syncOK : Bool
  closed : Bool
  renameOK : Bool
  cleanupOK : Bool

def sibling (name suffix : List Char) : List Char :=
  (if name.head? = some '.' then "artifact-".toList else ".artifact-".toList) ++ suffix

private def put (d : Directory) (name : List Char) (value : Option Bytes) : Directory :=
  fun k => if k = name then value else d k

/-- Exact size and an exact pread precede the padded word comparison. -/
def verify (source : Bytes) (o : Write) (mode : Mode) : Bool :=
  let s := o.stage
  let buf := s.contents.take (min source.length s.readLimit)
  s.written == source.length && o.chmodOK && o.syncOK &&
  o.descriptorAfter == s.created && s.contents.length == source.length &&
  o.modeAfter == mode.expected && buf.length == source.length &&
  HostPacking.compare source buf && o.closed &&
  s.siblingAfter == some s.created && s.targetAfter == s.prior

private theorem pread_exact (source : Bytes) (s : Stage)
    (len : s.contents.length = source.length) :
    let buf := s.contents.take (min source.length s.readLimit)
    buf.length = source.length ∧ HostPacking.compare source buf = true ↔
      source.length ≤ s.readLimit ∧ s.contents = source := by
  by_cases enough : source.length ≤ s.readLimit
  · rw [Nat.min_eq_left enough, List.take_of_length_le (Nat.le_of_eq len)]
    simp only [len, true_and, HostPacking.compare_exact len.symm, enough, eq_comm]
  · simp [List.length_take, len, enough, Nat.min_eq_right (Nat.le_of_not_ge enough), Nat.min_eq_left (Nat.le_of_not_ge enough),
      Nat.ne_of_lt (Nat.lt_of_not_ge enough)]

/-- Operations omitted by the older adapter are explicit extra guards.
The remaining checks refine the same descriptor and byte contract. -/
def metaOK (o : Write) (mode : Mode) : Prop :=
  o.chmodOK ∧ o.syncOK ∧ o.descriptorAfter = o.stage.created ∧
  o.modeAfter = mode.expected ∧ o.closed

theorem verify_exact (source : Bytes) (o : Write) (mode : Mode) :
    verify source o mode = true ↔ metaOK o mode ∧
      NativeFileProtocol.stage (some o.stage) source.length = some source := by
  simp only [verify, metaOK, NativeFileProtocol.stage, Option.bind_eq_bind, Option.bind_some,
    Bool.and_eq_true, beq_iff_eq]
  by_cases len : o.stage.contents.length = source.length
  · have h := pread_exact source o.stage len
    dsimp only at h
    split <;> grind
  · simp [len]

/-- A write first changes only the fresh sibling. Rename moves that entry,
not the requested bytes. Cleanup can fail, leaving the sibling in place.
On the exclusive path the local rename must also find no existing target. -/
def publish (d : Directory) (name suffix : List Char) (mode : Mode)
    (source : Bytes) (obs : Option Write) : Bool × Directory :=
  match obs with
  | none => (false, d)
  | some o =>
    let tmp := sibling name suffix
    if (d tmp).isSome || (mode == .exclusive && (o.stage.prior.isSome || (d name).isSome)) then
      (false, d)
    else
      let staged := put d tmp (some o.stage.contents)
      if verify source o mode && o.renameOK then
        (true, put (put staged tmp none) name (staged tmp))
      else if o.cleanupOK && o.stage.siblingAfter == some o.stage.created then
        (false, put staged tmp none)
      else (false, staged)

/-- State the condition for publication without assuming a successful stage
or byte match. Sibling collision, including on an absent destination, fails. -/
def Ready (d : Directory) (name suffix : List Char) (mode : Mode)
    (source : Bytes) (o : Write) : Prop :=
  d (sibling name suffix) = none ∧
  (mode = .exclusive → o.stage.prior = none ∧ d name = none) ∧
  metaOK o mode ∧ NativeFileProtocol.stage (some o.stage) source.length = some source ∧ o.renameOK

theorem publish_exact (d : Directory) (name suffix : List Char) (mode : Mode)
    (source : Bytes) (obs : Option Write) :
    let r := publish d name suffix mode source obs
    (r.1 = true ↔ ∃ o, obs = some o ∧ Ready d name suffix mode source o) ∧
      r.2 name = if r.1 then some source else d name := by
  cases obs with
  | none => simp [publish]
  | some o =>
    have ne : name ≠ sibling name suffix := (NativeFileProtocol.sibling_ne name suffix).symm
    have v := verify_exact source o mode
    have same (h : NativeFileProtocol.stage (some o.stage) source.length = some source) :
        o.stage.contents = source := by
      simp only [NativeFileProtocol.stage, Option.bind_eq_bind, Option.bind_some] at h
      split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
    simp only [publish, Ready, Option.some.injEq, exists_eq_left', Bool.or_eq_true,
      Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_ne_none]
    split
    · simp only [Bool.false_eq_true, ↓reduceIte]; grind
    · split
      · rename_i success
        have bytes := same (v.mp success.1).2
        simp only [put, ite_true, bytes]; grind
      · split <;> simp only [put, ite_eq_right ne, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- No path other than the destination and its private sibling is modified. -/
theorem publish_frame {d name suffix mode source obs k} (other : k ≠ name)
    (privateName : k ≠ sibling name suffix) :
    (publish d name suffix mode source obs).2 k = d k := by
  cases obs with
  | none => rfl
  | some o =>
    simp only [publish]
    split
    · rfl
    split
    · simp [put,other,privateName]
    split <;> simp [put,privateName]

end FormLang.Stage2.HostFile
