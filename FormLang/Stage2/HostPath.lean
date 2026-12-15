import FormLang.Stage2.HostPathSibling

/-! Raw ABI refinement of the single-file publication algorithm in
`bootstrap/files.form`. We use an unsigned, stable memory snapshot, the
little-endian transfers of `HostPacking`, and `HostFile`'s faithful syscall
observations, stable entries in a trusted parent and unambiguous atomic local
rename. `pin` identifies the directory opened from the exact parent bytes.
Different spellings may resolve to the same directory. Failure to pin or
other failure before staging is represented by `obs = none`. `random` is the
getrandom response, with an error represented by a non-full response.

This is not a host execution or syscall proof. It gives no guarantee about
randomness quality, concurrent interference, crash durability or cleanup. -/
namespace FormLang.Stage2.HostPath
open Artifact (Bytes)
open NativeFileProtocol (Identity)

/-- The common guards at entry, before mode-dependent sizes are measured. -/
abbrev Header (m : Memory) : Prop :=
  1 ≤ m 50000 ∧ m 50000 ≤ 5 ∧ m 50003 ≤ 8388608 ∧ HostPacking.Width (m 50004)

def request (m : Memory) : Option Parts :=
  if Header m then pathname m (m 50001) (m 50000) else none

theorem request_exact {m s} :
    request m = some s ↔ Header m ∧ Valid m (m 50001) (m 50000) s := by
  unfold request
  split
  · rename_i ok; rw [and_iff_right ok, pathname_exact]
  · rename_i bad; simp [bad]

/-- Write data is the exact measured prefix of the supplied word span.
Even for a zero byte count the start pointer must be in range. -/
def Payload (m : Memory) (source : Bytes) : Prop :=
  ∃ count, 100000 ≤ m 50002 ∧ m 50002 < 10000000 ∧ m 50002 + count ≤ 10000000 ∧
    m 50003 = m 50004 * count ∧
    (∀ w ∈ cells m (m 50002) count, w < 256 ^ m 50004) ∧
    source = (cells m (m 50002) count).flatMap (Backend.Rv64.le · (m 50004))

private def payload (m : Memory) : Option Bytes := do
  let span ← HostPacking.measure (m 50002) (m 50003) (m 50004)
  HostPacking.pack (m 50004) (cells m (m 50002) span.count)

private theorem payload_exact {m source} (ok : Header m) :
    payload m = some source ↔ Payload m source := by
  rw [payload, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨span, measured, packed⟩
    obtain ⟨_, _, low, high, addr, size, _⟩ := HostPacking.measure_exact.mp measured
    exact ⟨span.count, low, high, addr, size, (HostPacking.pack_exact.mp packed).2⟩
  · rintro ⟨count, low, high, addr, size, data⟩
    exact ⟨⟨count, m 50003 / 8⟩,
      HostPacking.measure_exact.mpr ⟨ok.2.2.1, ok.2.2.2, low, high, addr, size, rfl⟩,
      HostPacking.pack_exact.mpr ⟨ok.2.2.2, data⟩⟩

/-- `prepare` is only the publication branch. Modes 1 and 2 are inputs. -/
def prepare (m : Memory) : Option (Parts × Bytes) := do
  let s ← request m
  if m 50000 ≤ 2 then none else
    let source ← payload m
    some (s, source)

structure Admitted (m : Memory) (s : Parts) (source : Bytes) : Prop where
  header : Header m
  write : 2 < m 50000
  path : Valid m (m 50001) (m 50000) s
  data : Payload m source

theorem prepare_exact {m s source} : prepare m = some (s, source) ↔ Admitted m s source := by
  rw [prepare, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨t, entry, rest⟩
    obtain ⟨header, valid⟩ := request_exact.mp entry
    split at rest <;> try contradiction
    rename_i write
    obtain ⟨bs, packed, same⟩ := Option.bind_eq_some_iff.mp rest
    cases same
    exact ⟨header, Nat.lt_of_not_ge write, valid, (payload_exact header).mp packed⟩
  · intro ok
    refine ⟨s, request_exact.mpr ⟨ok.header, ok.path⟩, ?_⟩
    rw [ite_eq_right (Nat.not_le.mpr ok.write), (payload_exact ok.header).mpr ok.data]
    rfl

theorem Admitted.length {m s source} (ok : Admitted m s source) : source.length = m 50003 := by
  obtain ⟨count, _, _, _, size, data⟩ := ok.data
  have packed := HostPacking.pack_exact.mpr ⟨ok.header.2.2.2, data⟩
  rw [HostPacking.pack_length packed, size]
  simp [cells]

/-- The three command-5 results for the pinned parent, destination and
private sibling. These include the NUL, unlike directory entry keys. -/
theorem Admitted.transfers {m s source random} (ok : Admitted m s source)
    (full : random.length = 16) :
    HostPacking.pack 1 (pathWords m (m 50001) (m 50000) s) = some (s.parent ++ [0]) ∧
    HostPacking.pack 1 (nameWords m (m 50001) s) = some (s.name ++ [0]) ∧
    HostPacking.pack 1 (stageWords m (m 50001) s random) = some (stageName s.name random ++ [0]) := by
  obtain ⟨parent, name⟩ := pack_path (pathname_exact.mpr ok.path)
  rw [ite_eq_right (Nat.not_le.mpr ok.write)] at parent
  exact ⟨parent, name, pack_stage ok.path full⟩

def mode (m : Memory) : HostFile.Mode :=
  if m 50000 = 3 then .regular else if m 50000 = 4 then .executable else .exclusive

private theorem exclusive {m s source} (ok : Admitted m s source) :
    mode m = .exclusive ↔ m 50000 = 5 := by
  have low := ok.write
  have high := ok.header.2.1
  have cases : m 50000 = 3 ∨ m 50000 = 4 ∨ m 50000 = 5 := by omega
  rcases cases with h | h | h <;> simp [mode, h]

/-- A directory identity, not a spelling of a pathname, selects the table.
Entries are keyed by *bytes*, including for non-UTF-8 paths. -/
abbrev Files := Identity → Bytes → Option Bytes

private def directory (fs : Files) (id : Identity) : HostFile.Directory :=
  fun k => fs id (k.map Char.toUInt8)

/-- A non-full random response fails before creating anything. After
exclusive creation only `HostFile.publish` can commit, in the pinned parent. -/
def publish (m : Memory) (pin : Bytes → Identity) (fs : Files) (random : Bytes)
    (obs : Option HostFile.Write) : Bool × Files :=
  match prepare m with
  | none => (false, fs)
  | some (s, source) =>
    if random.length = 16 then
      let id := pin s.parent
      let r := HostFile.publish (directory fs id) (key s.name) (key (hex random)) (mode m) source obs
      (r.1, fun p k => if p = id then r.2 (key k) else fs p k)
    else (false, fs)

/-- Raw success conditions. The stage must be absent, even though its name
is provably distinct from the target. Mode 5 also requires target absence. -/
def Ready (m : Memory) (id : Identity) (fs : Files) (s : Parts) (source random : Bytes)
    (obs : Option HostFile.Write) : Prop :=
  random.length = 16 ∧ ∃ o, obs = some o ∧ fs id (stageName s.name random) = none ∧
    (m 50000 = 5 → o.stage.prior = none ∧ fs id s.name = none) ∧
    HostFile.metaOK o (mode m) ∧ NativeFileProtocol.stage (some o.stage) (m 50003) = some source ∧
    o.renameOK

/-- The actual parent and basename are obtained from the raw path, the
suffix from the observed random bytes, and the payload from the measured
source cells. Failed publication never changes the destination. -/
theorem publish_exact {m s source} (ok : Admitted m s source) (pin : Bytes → Identity)
    (fs : Files) (random : Bytes) (obs : Option HostFile.Write) :
    let id := pin s.parent
    let r := publish m pin fs random obs
    (r.1 = true ↔ Ready m id fs s source random obs) ∧
    r.2 id s.name = if r.1 then some source else fs id s.name := by
  have spec := HostFile.publish_exact (directory fs (pin s.parent)) (key s.name) (key (hex random))
    (mode m) source obs
  rw [publish, prepare_exact.mpr ok]
  by_cases full : random.length = 16
  · simp only [full, ↓reduceIte, Ready, true_and]
    simpa only [HostFile.Ready, ← key_stageName, directory, key_bytes, exclusive ok, ok.length] using spec
  · simp [full, Ready]

theorem publish_reject {m pin fs random obs} (bad : (¬∃ s source, Admitted m s source) ∨
    random.length ≠ 16) : publish m pin fs random obs = (false, fs) := by
  unfold publish
  cases prep : prepare m with
  | none => rfl
  | some pair =>
    obtain ⟨s, source⟩ := pair
    have short := bad.resolve_left (fun h => h ⟨s, source, prepare_exact.mp prep⟩)
    simp [short]

/-- Distinction from the target is unconditional, but freshness is not.
An existing sibling blocks exclusive creation and cannot be cleaned up. -/
theorem publish_collision {m s source pin fs random obs} (ok : Admitted m s source)
    (busy : fs (pin s.parent) (stageName s.name random) ≠ none) :
    publish m pin fs random obs = (false, fs) := by
  by_cases full : random.length = 16
  · have clash : (directory fs (pin s.parent)
        (HostFile.sibling (key s.name) (key (hex random)))).isSome = true := by
      rw [← key_stageName, directory, key_bytes]
      exact Option.isSome_iff_ne_none.mpr busy
    have fail : HostFile.publish (directory fs (pin s.parent)) (key s.name) (key (hex random))
        (mode m) source obs = (false, directory fs (pin s.parent)) := by
      cases obs <;> simp [HostFile.publish, clash]
    simp only [publish, prepare_exact.mpr ok, full, ↓reduceIte, fail]
    congr 1
    funext p k
    split
    · subst p; rw [directory, key_bytes]
    · rfl
  · exact publish_reject (.inr full)

theorem publish_success (m pin fs random obs) :
    (publish m pin fs random obs).1 = true ↔
      ∃ s source, Admitted m s source ∧ Ready m (pin s.parent) fs s source random obs := by
  constructor
  · intro success
    cases prep : prepare m with
    | none => simp [publish, prep] at success
    | some pair =>
      obtain ⟨s, source⟩ := pair
      have ok := prepare_exact.mp prep
      exact ⟨s, source, ok, (publish_exact ok pin fs random obs).1.mp success⟩
  · rintro ⟨s, source, ok, ready⟩
    exact (publish_exact ok pin fs random obs).1.mpr ready

/-- Only two byte names in one pinned directory can change, including on
cleanup failure. No inequality between parent path spellings is required. -/
theorem publish_frame {m s source pin fs random obs p k} (ok : Admitted m s source)
    (other : p = pin s.parent → k ≠ s.name ∧ k ≠ stageName s.name random) :
    (publish m pin fs random obs).2 p k = fs p k := by
  rw [publish, prepare_exact.mpr ok]
  by_cases full : random.length = 16
  · by_cases same : p = pin s.parent
    · obtain ⟨target, privateName⟩ := other same
      subst p
      have ne : key k ≠ HostFile.sibling (key s.name) (key (hex random)) := by
        rw [← key_stageName]; exact fun h => privateName (key_eq.mp h)
      simp only [full, ↓reduceIte, HostFile.publish_frame (fun h => target (key_eq.mp h)) ne,
        directory, key_bytes]
    · simp [full, same]
  · simp [full]

end FormLang.Stage2.HostPath
