import FormLang.Stage2.HostFile
import FormLang.Stage2.HostPathScan
import FormLang.Stage2.ProofImports

/-! Inputs to the normal `.form` branch of `bootstrap/compile.form`. Paths are
raw bytes **excluding** their NUL. Assume the caller supplies a stable path
in the host address window, disjoint scratch, and the literal `.form` at
`[1013]`. The root observation uses mode `1 + [79]` (1 or 2), and siblings
use mode 2. `none` includes failed lookup/open, nonregular files, disallowed
links and transport errors. As in `HostFile`, rely on faithful stat/descriptor
observations and stable regular contents at offset zero. No syscall, machine
execution, concurrent filesystem or physical non-aliasing guarantee. -/
namespace FormLang.Stage2.ProofInbox
open Artifact (codes)
open ProofJobs ProofImports

abbrev Path := Artifact.Bytes
abbrev Observations := Path → Option HostFile.Read

def suffix : Path := [46,102,111,114,109]

structure Root where
  dir : Path
  stem : Path
  deriving DecidableEq

/-- The slash, if present, belongs to `dir`. Only the basename must fit in
255 bytes. Unlike sibling identifiers the root may contain punctuation. -/
structure Root.Valid (path : Path) (r : Root) : Prop where
  raw : path = r.dir ++ (r.stem ++ suffix)
  clean : 0 ∉ path
  short : path.length < 4096
  split : HostPath.Parts.Separated ⟨r.dir,r.stem ++ suffix⟩
  nonempty : r.stem ≠ []
  size : r.stem.length ≤ 250

/-- Use an arbitrary in-window representative to reuse the shared host path
scanner. `Root.Valid.abi` below also works at the caller's actual address. -/
private def memory (p : Nat) (path : Path) : HostPath.Memory :=
  let words := codes (path ++ [0])
  fun q => words[q - p]?.getD 0

private theorem through (p : Nat) {path : Path} (h : 0 ∉ path) :
    HostPath.Through (memory p path) p path := by
  apply HostPath.through_exact.mpr
  refine ⟨h,?_⟩
  apply List.ext_getElem
  · simp [HostPath.cells,codes]
  · intro i _ hi
    simp [HostPath.cells,memory,List.getElem?_eq_getElem hi]

def rootName (path : Path) : Option Root := do
  if 0 ∈ path then none else
  let s ← HostPath.pathname (memory 100000 path) 100000 1
  let n := s.name.length - 5
  if n > 0 ∧ s.name.drop n = suffix then some ⟨s.dir,s.name.take n⟩ else none

variable {path dir : Path} {r : Root} {name src : Cells}

theorem Root.Valid.abi (ok : r.Valid path) {m p mode} (read : mode ≤ 2)
    (words : HostPath.Through m p path) (low : 100000 ≤ p) (high : p + path.length < 10000000) :
    HostPath.pathname m p mode = some ⟨r.dir,r.stem ++ suffix⟩ := by
  have raw : HostPath.Parts.raw ⟨r.dir,r.stem ++ suffix⟩ = path := ok.raw.symm
  apply HostPath.pathname_exact.mpr
  refine ⟨raw.symm ▸ words,?_,ok.split,?_,?_,Or.inl read⟩
  · rw [raw]; exact ⟨low,ok.short,high⟩
  · simp [suffix]
  · simpa [suffix] using ok.size

theorem rootName_iff : rootName path = some r ↔ r.Valid path := by
  constructor
  · intro h
    unfold rootName at h
    split at h <;> try contradiction
    rename_i clean
    obtain ⟨s,got,rest⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at rest
    split at rest <;> try contradiction
    rename_i guard
    cases rest
    have valid := HostPath.pathname_exact.mp got
    have eq := (through 100000 clean).unique valid.words
    have name : s.name.take (s.name.length - 5) ++ suffix = s.name := by
      rw [←guard.2,List.take_append_drop]
    refine ⟨?_,clean,eq.symm ▸ valid.window.2.1,?_,?_,?_⟩
    · simp only [name]; exact eq
    · simp only [name]; exact valid.separated
    · apply List.length_pos_iff.mp
      rw [List.length_take]; omega
    · rw [List.length_take]
      have small := valid.legal.2.1
      omega
  · intro ok
    have got := ok.abi (mode := 1) (by decide) (through 100000 ok.clean) (by decide)
      (by have := ok.short; omega)
    have pos := List.length_pos_iff.mpr ok.nonempty
    simp [rootName,ok.clean,got,show suffix.length = 5 from rfl,pos]

/-- Path written starting at 200000. The conversion to bytes is exact on
accepted names, with no slash, dot, NUL or Unicode case conversion. -/
def sibling (dir : Path) (name : Cells) := dir ++ (name.map Nat.toUInt8 ++ suffix)

structure Request (dir : Path) (name : Cells) : Prop where
  id : identifier name = true
  size : name.length ≤ 250
  short : (sibling dir name).length < 4096

theorem identifier_bytes (h : identifier name = true) :
    name ≠ [] ∧ ∀ c ∈ name, 48 ≤ c ∧ c ≤ 122 := by
  cases name with
  | nil => contradiction
  | cons c cs =>
    simp only [identifier,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      ProofSource.identChar] at h
    refine ⟨by simp,List.forall_mem_cons.mpr ⟨by omega,?_⟩⟩
    intro x hx
    have := h.2 x hx
    omega

theorem identifier_codes (h : identifier name = true) : codes (name.map Nat.toUInt8) = name := by
  rw [codes,List.map_map]
  exact List.map_congr_left (g := id) (fun c hc => UInt8.toNat_ofNat_of_lt'
    (by have := (identifier_bytes h).2 c hc; change c < 256; omega)) |>.trans (List.map_id _)

theorem Request.separated (req : Request dir name) :
    0 ∉ name.map Nat.toUInt8 ∧ 46 ∉ name.map Nat.toUInt8 ∧ 47 ∉ name.map Nat.toUInt8 := by
  have bound (x : UInt8) (hx : x ∈ name.map Nat.toUInt8) : 48 ≤ x.toNat := by
    apply ((identifier_bytes req.id).2 x.toNat ?_).1
    rw [←identifier_codes req.id]
    exact List.mem_map_of_mem hx
  exact ⟨fun h => absurd (bound 0 h) (by decide),fun h => absurd (bound 46 h) (by decide),
    fun h => absurd (bound 47 h) (by decide)⟩

theorem Request.clean (ok : r.Valid path) (req : Request r.dir name) :
    0 ∉ sibling r.dir name := by
  have dir : 0 ∉ r.dir := fun h => ok.clean (ok.raw.symm ▸ List.mem_append_left _ h)
  simp [sibling,dir,req.separated.1,suffix]

theorem Request.abi (ok : r.Valid path) (req : Request r.dir name) {m}
    (words : HostPath.Through m 200000 (sibling r.dir name)) :
    HostPath.pathname m 200000 2 = some ⟨r.dir,name.map Nat.toUInt8 ++ suffix⟩ := by
  have short := req.short
  apply HostPath.pathname_exact.mpr
  refine ⟨words,⟨by decide,short,?_⟩,⟨ok.split.1,?_⟩,?_,?_,Or.inl (by decide)⟩
  · change 200000 + (sibling r.dir name).length < 10000000; omega
  · simp [req.separated.2.2,suffix]
  · simp [suffix]
  · simpa [suffix] using req.size

theorem Root.Valid.path_eq (ok : r.Valid path) : sibling r.dir (codes r.stem) = path := by
  rw [ok.raw,sibling,codes,List.map_map]
  simp [Function.comp_def,Nat.toUInt8]

theorem sibling_injective {other} (a : identifier name = true) (b : identifier other = true)
    (eq : sibling dir name = sibling dir other) : name = other := by
  have same := List.append_cancel_right (List.append_cancel_left eq)
  rw [←identifier_codes a,same,identifier_codes b]

/-- All checks on a single descriptor, independent of the caller's remaining
capacity. `limit` here is the amount the OS will deliver, not `[50003]`. -/
structure Full (o : HostFile.Read) (src : Cells) : Prop where
  same : o.descriptor = o.entry
  stable : o.contents.length = o.size
  complete : o.size ≤ o.limit
  closed : o.closed = true
  bytes : src = codes o.contents
  nonempty : src ≠ []
  clean : 0 ∉ src

def Observed (obs : Observations) (path : Path) (src : Cells) : Prop :=
  ∃ o, obs path = some o ∧ Full o src

variable {obs : Observations} {data limit : Nat}

theorem Observed.valid (h : Observed obs path src) : 0 < src.length ∧ Bytes src := by
  obtain ⟨o,_,ok⟩ := h
  refine ⟨List.length_pos_iff.mpr ok.nonempty,?_⟩
  intro c hc
  have nz : c ≠ 0 := fun eq => ok.clean (eq ▸ hc)
  rw [ok.bytes,codes] at hc
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
  exact ⟨by omega,Nat.le_of_lt_succ b.toNat_lt⟩

/-- Device 20 followed by the host's nonempty and NUL checks. -/
def source (obs : Observations) (path : Path) (data limit : Nat) : Option Cells := do
  let o ← obs path
  let xs ← HostFile.read data limit 1 o
  if xs = [] ∨ 0 ∈ xs then none else some xs

theorem source_iff (low : 100000 ≤ data) (high : data < 10000000)
    (space : data + limit ≤ 10000000) (max : limit ≤ 8388608) :
    source obs path data limit = some src ↔ Observed obs path src ∧ src.length ≤ limit := by
  constructor
  · intro h
    obtain ⟨o,found,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,read,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i clean
    cases h
    obtain ⟨same,stable,bound,complete,closed,packed⟩ := HostFile.read_exact read
    have len : o.contents.length = src.length := by simpa using HostPacking.pack_length packed
    have bytes := HostPacking.unpack_pack packed
    rw [←len,HostPath.unpack_codes] at bytes
    exact ⟨⟨o,found,same,stable,complete,closed,bytes.symm,(not_or.mp clean).1,(not_or.mp clean).2⟩,by omega⟩
  · rintro ⟨⟨o,found,ok⟩,bound⟩
    have len : src.length = o.size := by rw [ok.bytes,codes,List.length_map,ok.stable]
    have measure : HostPacking.measure data o.size 1 = some ⟨o.size,o.size / 8⟩ :=
      HostPacking.measure_exact.mpr ⟨by omega,Or.inl rfl,low,high,by dsimp; omega,by simp,rfl⟩
    have full : o.contents.length ≤ min (o.size + 1) o.limit := by
      rw [ok.stable]; exact Nat.le_min.mpr ⟨Nat.le_succ _,ok.complete⟩
    have read : HostFile.read data limit 1 o = some src := by
      rw [HostFile.read,ite_eq_right (by omega),Option.bind_eq_bind,measure,Option.bind_some]
      simp only [ok.same,ok.stable,ne_eq,not_true_eq_false,or_self,ite_false,
        List.take_of_length_le full,ok.closed,and_self,ite_true]
      rw [←ok.stable,HostPath.unpack_codes,ok.bytes]
    simp [source,found,read,ok.nonempty,ok.clean]

end FormLang.Stage2.ProofInbox
