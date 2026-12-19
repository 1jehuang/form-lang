import FormLang.Stage2.LinuxSeedBuild
import FormLang.Stage2.AffineGuestCode

/-! Source-to-file admission of the Linux seed. `verify` does not run a
seed, read a digest, or use code extracted from the candidate to compile
its expected image. `verify_iff` relates its result to the independent
structural decoder. This does not authenticate the source snapshot, verify
module resolution or prove execution of the Form x86 emitter or launcher.

Both stages use this same all-byte admission. The resolved control-flow
proofs use the core that rebuilds the host. `Live.verify` uses exactly the
current checkout. A proof about a core program is *not* thereby a proof
about a different program in the live frontend. -/
namespace FormLang.Stage2.LinuxSeed
open Isa SelfHost
open Artifact (Bytes)

private def resourceRow (line : String) : Option (Nat × String) :=
  match line.toList with
  | a :: b :: c :: ' ' :: v :: vs =>
    if a.isDigit && b.isDigit && c.isDigit then
      some (100*(a.toNat-48) + 10*(b.toNat-48) + (c.toNat-48), String.ofList (v::vs))
    else none
  | _ => none

/-- The shipped `host.txt` format: three decimal digits, one space, value,
LF. Only rows 407..463 name modules. Require them in the emission order
used by `rebuild.form`, with no extra, missing, or repeated module rows. -/
def manifest (host : String) : Option (List (Nat × String)) := do
  let lines := host.splitOn "\n"
  let rows ← (if host.endsWith "\n" then lines.dropLast else lines).mapM resourceRow
  return rows.filterMap fun (n, v) => if 407 ≤ n ∧ n ≤ 463 then some (n-400, v) else none

def Source.key (s : Source) := (s.slot,s.path)

def resourceWords (host : String) := host.toUTF8.data.toList.map UInt8.toNat

/-- Full success contract, independent of the file under test. -/
structure FromSources (ss : List Source) (host : String) (b : Bundle) : Prop where
  listed : manifest host = some (ss.map Source.key)
  ordered : (ss.map Source.slot).Pairwise (· < ·)
  built : Built ss b.modules
  resources : b.resources = resourceWords host
  valid : b.Valid

def build (ss : List Source) (host : String) : Option Bundle :=
  if manifest host == some (ss.map Source.key) && decide ((ss.map Source.slot).Pairwise (· < ·)) then
    (ss.mapM Source.build).bind fun ms =>
      let b : Bundle := ⟨ms, resourceWords host⟩
      if b.check then some b else none
  else none

theorem build_iff {ss host b} : build ss host = some b ↔ FromSources ss host b := by
  simp only [build, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Option.bind_eq_some_iff, built_iff, Bundle.check_iff, Option.some.injEq]
  constructor
  · rintro ⟨⟨listed,order⟩,ms,built,valid,rfl⟩; exact ⟨listed,order,built,rfl,valid⟩
  · intro h
    refine ⟨⟨h.listed,h.ordered⟩,b.modules,h.built,?_,?_⟩ <;> rw [← h.resources]
    exact h.valid

theorem build_reject {ss host} : build ss host = none ↔ ¬ ∃ b, FromSources ss host b := by
  simp [Option.eq_none_iff_forall_ne_some, build_iff]

/-- Use the very same path literal for the manifest key and the file read. -/
local macro "seedFile(" n:num "," path:str "," named:term ")" : term =>
  `(Source.mk $n $path (include_str "../../" / $path) $named)

/-- Both images embed the complete resource table. Besides the Church
templates (100..126), this includes the release selector (132), the live
witness (553..569), and its positive receipt (579). Checking the module
paths alone would miss a change to the CLI or the required runtime claim. -/
def hostText : String := include_str "../../bootstrap/host.txt"
def registerSeed : String := include_str "../../bootstrap/registers-seed.form"

/-- The cold image mounts the stable control programs at the same manifest
paths as the corresponding live programs. Slot numbers, resources, backend
and all other programs agree. Selection is independent of the candidate. -/
inductive Stage where
  | core
  | live

local macro "frontend(" stage:term "," n:num "," file:str ")" : term =>
  `(Source.mk $n ("bootstrap/" ++ $file)
    (match ($stage) with
      | Stage.core => include_str "../../bootstrap/core/" / $file
      | Stage.live => include_str "../../bootstrap/" / $file) true)

def Stage.sources (s : Stage) : List Source :=
  [seedFile(7, "bootstrap/native.form", false),
   seedFile(8, "bootstrap/registers.form", true),
   frontend(s, 9, "imports.form"),
   frontend(s, 10, "parse.form"),
   frontend(s, 11, "term.form"),
   seedFile(12, "bootstrap/logic_source.form", true),
   seedFile(13, "bootstrap/logic.form", false),
   seedFile(14, "bootstrap/affine_source.form", true),
   seedFile(15, "bootstrap/affine.form", false),
   frontend(s, 16, "module.form"),
   seedFile(17, "bootstrap/linux.form", true),
   seedFile(18, "bootstrap/replay.form", true),
   seedFile(19, "bootstrap/release.form", true),
   seedFile(20, "bootstrap/files.form", true),
   seedFile(21, "bootstrap/proofs.form", true),
   frontend(s, 22, "driver.form"),
   frontend(s, 23, "compile.form"),
   seedFile(24, "bootstrap/rebuild.form", true),
   seedFile(25, "bootstrap/bootstrap.form", true),
   seedFile(26, "bootstrap/rv64.form", true),
   seedFile(27, "bootstrap/digest.form", true),
   seedFile(28, "bootstrap/archive.form", true),
   seedFile(29, "bootstrap/certify.form", true),
   seedFile(30, "bootstrap/targets.form", true),
   seedFile(31, "bootstrap/process.form", true),
   seedFile(32, "bootstrap/audit.form", true),
   seedFile(33, "bootstrap/publish.form", true),
   seedFile(34, "bootstrap/runtime.form", true),
   seedFile(35, "bootstrap/lake.form", true),
   seedFile(36, "bootstrap/provenance.form", true),
   seedFile(37, "bootstrap/simd.form", true),
   seedFile(38, "bootstrap/registry.form", true),
   seedFile(39, "bootstrap/contract.form", true),
   -- One kit codec: a 10 MiB raw tar arena, 8 MiB wire image and checked readback.
   seedFile(40, "bootstrap/tar.form", true),
   seedFile(41, "bootstrap/package.form", true),
   seedFile(42, "bootstrap/untar.form", true),
   seedFile(43, "bootstrap/kitrun.form", true),
   seedFile(44, "bootstrap/homes.form", true),
   seedFile(45, "bootstrap/x64.form", true),
   seedFile(46, "bootstrap/elf64.form", true),
   seedFile(47, "bootstrap/inductive.form", true),
   seedFile(48, "bootstrap/structure.form", true),
   seedFile(49, "bootstrap/spill.form", true),
   seedFile(50, "bootstrap/port.form", true),
   seedFile(51, "bootstrap/proclex.form", true),
   seedFile(52, "bootstrap/procdecl.form", true),
   seedFile(53, "bootstrap/procops.form", true),
   seedFile(54, "bootstrap/procemit.form", true),
   seedFile(55, "bootstrap/procs.form", true),
   seedFile(56, "bootstrap/definite.form", true),
   seedFile(57, "bootstrap/tactics.form", true),
   seedFile(58, "bootstrap/layout.form", true),
   seedFile(59, "bootstrap/data.form", true),
   seedFile(60, "bootstrap/subst.form", true),
   seedFile(61, "bootstrap/route.form", true),
   seedFile(62, "bootstrap/architecture.form", true),
   seedFile(63, "bootstrap/obligations.form", true)]

theorem Stage.slots (s : Stage) : s.sources.map Source.slot = List.range' 7 57 := by
  cases s <;> rfl

theorem stage_keys : Stage.core.sources.map Source.key = Stage.live.sources.map Source.key := by
  rfl

abbrev sources := Stage.core.sources

theorem source_slots : sources.map Source.slot = List.range' 7 57 := Stage.core.slots

/-- In addition to the physical source files, independently cross-check the
compiler and affine proof's programs and the plain Sys assembler seed. The
comparison is on *untruncated* natural records, not a digest or low bits. -/
private def hasCode (b : Bundle) (id : Nat) (code : List Instr) :=
  b.modules.any fun m => m.slot == id && assemble m.code == assemble code

private theorem hasCode_iff {b id code} : hasCode b id code = true ↔ ⟨id,code⟩ ∈ b.modules := by
  simp only [hasCode, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨m,mem,rfl,same⟩
    have eq := congrArg decodeAll same
    rw [decode_assemble, decode_assemble, Option.some.injEq] at eq
    subst code; exact mem
  · intro mem; exact ⟨_,mem,rfl,rfl⟩

private def pinned (b : Bundle) : Bool :=
  hasCode b 7 NativeBootstrap.seedCode && hasCode b 15 (compile AffineGuest.program) &&
    match Front.parseString registerSeed with
    | some (.asm code) => hasCode b 8 code
    | _ => false

structure Stage.Shipped (stage : Stage) (b : Bundle) : Prop extends FromSources stage.sources hostText b where
  native : ⟨7, NativeBootstrap.seedCode⟩ ∈ b.modules
  affine : ⟨15, compile AffineGuest.program⟩ ∈ b.modules
  assembler : ∃ code, Front.parseString registerSeed = some (.asm code) ∧ ⟨8,code⟩ ∈ b.modules

/-- Independently rebuild the expected contents. Failure to compile even
one source or to match the manifest makes the test fail for *all* files. -/
def Stage.expected (stage : Stage) : Option Bundle := (build stage.sources hostText).filter pinned

private theorem assembler_iff (b : Bundle) (p : Option Stmt) :
    (match p with | some (.asm code) => hasCode b 8 code | _ => false) = true ↔
      ∃ code, p = some (.asm code) ∧ ⟨8,code⟩ ∈ b.modules := by
  cases p with
  | none => simp
  | some p => cases p <;> simp [hasCode_iff]

theorem expected_iff {stage : Stage} {b} : stage.expected = some b ↔ stage.Shipped b := by
  rw [Stage.expected, Option.filter_eq_some_iff, build_iff, pinned, Bool.and_eq_true,
    Bool.and_eq_true, hasCode_iff, hasCode_iff, assembler_iff]
  exact ⟨fun ⟨build,⟨native,affine⟩,asm⟩ => ⟨build,native,affine,asm⟩,
    fun h => ⟨h.toFromSources,⟨h.native,h.affine⟩,h.assembler⟩⟩

/-- The production comparison is whole-file equality. -/
def Stage.verify (stage : Stage) (bs : Bytes) : Bool := stage.expected.map serialize == some bs

/-- Historical entry points apply to the actual cold compiler. -/
abbrev Shipped := Stage.core.Shipped
abbrev expected := Stage.core.expected
abbrev verify := Stage.core.verify

/- The installed compiler has a distinct, mandatory whole-file receipt. -/
namespace Live
abbrev sources := Stage.live.sources
abbrev Shipped := Stage.live.Shipped
abbrev expected := Stage.live.expected
abbrev verify := Stage.live.verify
end Live

variable {stage : Stage}

theorem verify_iff {bs} : stage.verify bs = true ↔ ∃ b, stage.Shipped b ∧ decode bs = some b := by
  rw [Stage.verify, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b,good,rfl⟩
    have shipped := expected_iff.mp good
    exact ⟨b,shipped,roundtrip shipped.valid⟩
  · rintro ⟨b,shipped,file⟩
    exact ⟨b,expected_iff.mpr shipped,(decode_exact.mp file).2.symm⟩

/-- A *different* valid ELF still fails this check. The general structural
`decode` alone intentionally does not establish source identity. -/
theorem reject_change {bs other} (ok : stage.verify bs = true) (different : other ≠ bs) :
    stage.verify other = false := by
  unfold Stage.verify at *
  rw [beq_iff_eq.mp ok, beq_eq_false_iff_ne]
  exact fun h => different (Option.some.inj h.symm)

theorem verified_slots {bs b} (ok : stage.verify bs = true) (file : decode bs = some b) :
    b.modules.map Module.slot = List.range' 7 57 ∧ b.resources = resourceWords hostText ∧
    Sections bs b ∧ (∀ id, id < 64 → (address bs id = some 0 ↔ id < 7)) := by
  obtain ⟨d,shipped,decoded⟩ := verify_iff.mp ok
  cases Option.some.inj (decoded.symm.trans file)
  have ids := shipped.built.slots.trans stage.slots
  refine ⟨ids,shipped.resources,sections file,?_⟩
  intro id idx
  rw [address_zero file idx, ids, List.mem_range']
  constructor
  · intro absent
    by_cases inside : 7 ≤ id
    · exact (absent ⟨id-7,by omega,by omega⟩).elim
    · omega
  · rintro out ⟨i,lt,eq⟩; omega

/-- Exact coverage in both directions, including unreachable instructions. -/
theorem verified_extract {bs id code} (ok : stage.verify bs = true) :
    extract bs id = some code ↔ ∃ s ∈ stage.sources, s.Produces ⟨id,code⟩ := by
  obtain ⟨b,shipped,file⟩ := verify_iff.mp ok
  rw [extract_exact file, shipped.built.member_iff]

/-- All but the six control programs have identical source records, not
merely equal keys. Both receipts are necessary to transport extracted code. -/
def shared (s : Source) : Bool := ![9,10,11,16,22,23].contains s.slot

theorem shared_sources : sources.filter shared = Live.sources.filter shared := by
  rfl

theorem shared_code {core host : Bytes} {s : Source}
    (cold : verify core = true) (live : Live.verify host = true)
    (listed : s ∈ sources) (same : shared s = true) :
    ∃ code, extract core s.slot = some code ∧ extract host s.slot = some code := by
  have both := List.mem_filter.mpr ⟨listed, same⟩
  rw [shared_sources] at both
  obtain ⟨b, built, _⟩ := verify_iff.mp cold
  obtain ⟨⟨id,code⟩,_,made⟩ := built.built.produces listed
  have eq : id = s.slot := made.1
  subst id
  exact ⟨code, (verified_extract cold).mpr ⟨s,listed,made⟩,
    (verified_extract live).mpr ⟨s,(List.mem_filter.mp both).1,made⟩⟩

/-- Connect the decoder to three other concrete program identities. -/
theorem verified_programs {bs} (ok : stage.verify bs = true) :
    extract bs 7 = some NativeBootstrap.seedCode ∧
    extract bs 15 = some (compile AffineGuest.program) ∧
    ∃ code, Front.parseString registerSeed = some (.asm code) ∧ extract bs 8 = some code := by
  obtain ⟨b,shipped,file⟩ := verify_iff.mp ok
  simp only [extract_exact file]
  exact ⟨shipped.native,shipped.affine,shipped.assembler⟩

/-- Every source has an embedded module. Fetching the **extracted slot 7**
records as Form code, on that source's Sys text, recovers its exact stage
bytes in the backend frame. This is not execution of slot 7 as x86 code. -/
theorem verified_source {bs s} (ok : stage.verify bs = true) (mem : s ∈ stage.sources) :
    ∃ b pre m post xs compiler, decode bs = some b ∧ b.modules = pre ++ m :: post ∧
      s.Produces m ∧ Embedded bs b pre m ∧ s.Text xs ∧ extract bs 7 = some compiler ∧
      ∀ initial : MSt,
        let start := {initial with mem := loadImg initial.mem Front.TXT (xs ++ [0])}
        ∃ out cost, StepsF (fetchW (loadImg start.mem OUT (assemble compiler)) OUT compiler.length)
            0 start NativeBootstrap.entryPC out cost ∧
          out.mem LENW = OUT + 4*m.code.length ∧ At out.mem OUT (assemble m.code) ∧
          Artifact.dump out.mem (out.mem LENW - OUT) =
            slice (bytes b.frame) (8*(inputOffset pre+2)) (32*m.code.length) := by
  obtain ⟨b,shipped,file⟩ := verify_iff.mp ok
  obtain ⟨m,inside,made⟩ := shipped.built.produces mem
  obtain ⟨pre,post,order⟩ := List.append_of_mem inside
  have embed := embedded file order
  obtain ⟨xs,text,run⟩ := made.fetched
  refine ⟨b,pre,m,post,xs,NativeBootstrap.seedCode,file,order,made,embed,text,
    (verified_programs ok).1,?_⟩
  rw [embed.stage]
  exact run

end FormLang.Stage2.LinuxSeed
