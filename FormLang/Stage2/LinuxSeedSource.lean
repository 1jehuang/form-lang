import FormLang.Stage2.LinuxSeedBuild
import FormLang.Stage2.AffineGuestCode

/-! Source-to-file admission of the Linux seed. `verify` does not run a
seed, read a digest, or use code extracted from the candidate to compile
its expected image. `verify_iff` relates its result to the independent
structural decoder. This does not authenticate the source snapshot, verify
module resolution or prove execution of the Form x86 emitter or launcher. -/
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

def hostText : String := include_str "../../bootstrap/host.txt"
def registerSeed : String := include_str "../../bootstrap/registers-seed.form"

def sources : List Source :=
  [seedFile(7, "bootstrap/native.form", false),
   seedFile(8, "bootstrap/registers.form", true),
   seedFile(9, "bootstrap/imports.form", true),
   seedFile(10, "bootstrap/parse.form", true),
   seedFile(11, "bootstrap/term.form", true),
   seedFile(12, "bootstrap/logic_source.form", true),
   seedFile(13, "bootstrap/logic.form", false),
   seedFile(14, "bootstrap/affine_source.form", true),
   seedFile(15, "bootstrap/affine.form", false),
   seedFile(16, "bootstrap/module.form", true),
   seedFile(17, "bootstrap/linux.form", true),
   seedFile(18, "bootstrap/replay.form", true),
   seedFile(19, "bootstrap/release.form", true),
   seedFile(20, "bootstrap/files.form", true),
   seedFile(21, "bootstrap/proofs.form", true),
   seedFile(22, "bootstrap/driver.form", true),
   seedFile(23, "bootstrap/compile.form", true),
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
   seedFile(40, "bootstrap/tar.form", true),
   seedFile(41, "bootstrap/package.form", true),
   seedFile(42, "bootstrap/untar.form", true),
   seedFile(43, "bootstrap/kitrun.form", true)]

theorem source_slots : sources.map Source.slot = List.range' 7 37 := by decide +kernel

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

structure Shipped (b : Bundle) : Prop extends FromSources sources hostText b where
  native : ⟨7, NativeBootstrap.seedCode⟩ ∈ b.modules
  affine : ⟨15, compile AffineGuest.program⟩ ∈ b.modules
  assembler : ∃ code, Front.parseString registerSeed = some (.asm code) ∧ ⟨8,code⟩ ∈ b.modules

/-- Independently rebuild the expected contents. Failure to compile even
one source or to match the manifest makes the test fail for *all* files. -/
def expected : Option Bundle := (build sources hostText).filter pinned

private theorem assembler_iff (b : Bundle) (p : Option Stmt) :
    (match p with | some (.asm code) => hasCode b 8 code | _ => false) = true ↔
      ∃ code, p = some (.asm code) ∧ ⟨8,code⟩ ∈ b.modules := by
  cases p with
  | none => simp
  | some p => cases p <;> simp [hasCode_iff]

theorem expected_iff {b} : expected = some b ↔ Shipped b := by
  rw [expected, Option.filter_eq_some_iff, build_iff, pinned, Bool.and_eq_true,
    Bool.and_eq_true, hasCode_iff, hasCode_iff, assembler_iff]
  exact ⟨fun ⟨build,⟨native,affine⟩,asm⟩ => ⟨build,native,affine,asm⟩,
    fun h => ⟨h.toFromSources,⟨h.native,h.affine⟩,h.assembler⟩⟩

/-- The production comparison is whole-file equality. -/
def verify (bs : Bytes) : Bool := expected.map serialize == some bs

theorem verify_iff {bs} : verify bs = true ↔ ∃ b, Shipped b ∧ decode bs = some b := by
  rw [verify, beq_iff_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨b,good,rfl⟩
    have shipped := expected_iff.mp good
    exact ⟨b,shipped,roundtrip shipped.valid⟩
  · rintro ⟨b,shipped,file⟩
    exact ⟨b,expected_iff.mpr shipped,(decode_exact.mp file).2.symm⟩

/-- A *different* valid ELF still fails this check. The general structural
`decode` alone intentionally does not establish source identity. -/
theorem reject_change {bs other} (ok : verify bs = true) (different : other ≠ bs) :
    verify other = false := by
  unfold verify at *
  rw [beq_iff_eq.mp ok, beq_eq_false_iff_ne]
  exact fun h => different (Option.some.inj h.symm)

theorem verified_slots {bs b} (ok : verify bs = true) (file : decode bs = some b) :
    b.modules.map Module.slot = List.range' 7 37 ∧ b.resources = resourceWords hostText ∧
    Sections bs b ∧ (∀ id, id < 64 → (address bs id = some 0 ↔ id < 7 ∨ 43 < id)) := by
  obtain ⟨d,shipped,decoded⟩ := verify_iff.mp ok
  cases Option.some.inj (decoded.symm.trans file)
  have ids := shipped.built.slots.trans source_slots
  refine ⟨ids,shipped.resources,sections file,?_⟩
  intro id idx
  rw [address_zero file idx, ids, List.mem_range']
  constructor
  · intro absent
    by_cases inside : 7 ≤ id ∧ id ≤ 43
    · exact (absent ⟨id-7,by omega,by omega⟩).elim
    · omega
  · rintro out ⟨i,lt,eq⟩; omega

/-- Exact coverage in both directions, including unreachable instructions. -/
theorem verified_extract {bs id code} (ok : verify bs = true) :
    extract bs id = some code ↔ ∃ s ∈ sources, s.Produces ⟨id,code⟩ := by
  obtain ⟨b,shipped,file⟩ := verify_iff.mp ok
  rw [extract_exact file, shipped.built.member_iff]

/-- Connect the decoder to three other concrete program identities. -/
theorem verified_programs {bs} (ok : verify bs = true) :
    extract bs 7 = some NativeBootstrap.seedCode ∧
    extract bs 15 = some (compile AffineGuest.program) ∧
    ∃ code, Front.parseString registerSeed = some (.asm code) ∧ extract bs 8 = some code := by
  obtain ⟨b,shipped,file⟩ := verify_iff.mp ok
  simp only [extract_exact file]
  exact ⟨shipped.native,shipped.affine,shipped.assembler⟩

/-- Every source has an embedded module. Fetching the **extracted slot 7**
records as Form code, on that source's Sys text, recovers its exact stage
bytes in the backend frame. This is not execution of slot 7 as x86 code. -/
theorem verified_source {bs s} (ok : verify bs = true) (mem : s ∈ sources) :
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
