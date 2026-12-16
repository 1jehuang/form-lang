import FormLang.Stage2.HostElf
import FormLang.Stage2.NativeApplication
import FormLang.Stage2.NativeTotal

/-! Composition for ordinary scalar Sys text. The input and output byte
streams, ELF, descriptor observations and destination are linked to the
same compilation. The application starts in *fresh* data memory. The host
model is at the syscall and buffer boundaries, not x86-64 execution of the
Linux driver. All compiler accesses are proved to stay in the data window
above UART. An arbitrary consumer program needs its own safety argument. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64 NativePhysical
open HostFile (Directory Request)

/-- No stage action is needed to decide whether the result is a correct
application image. The client-facing postcondition uses the actual directory
lookup, not an assumed readback or the pre-publication byte string. -/
def Delivered (p : Stmt) (dir : Directory) (req : Request) (cells : Nat → Nat) (size : Nat) : Prop :=
  let result := HostFile.install dir req cells size
  (result.1 = false → result.2 req.name = dir req.name) ∧
  (result.1 = true ↔ HostFile.Accepted dir req (output cells)) ∧
  (result.1 = true → ∃ bytes, result.2 req.name = some bytes ∧
    bytes = output cells ∧ req.check bytes ∧ Application p bytes)

theorem deliver {p m size file} (commit : Commit m size file) (app : Application p file)
    (dir : Directory) (req : Request) : Delivered p dir req m size := by
  obtain ⟨ok, entry⟩ := HostFile.install_commit commit dir req
  have same := commit.valid.2.2.2
  unfold Delivered
  dsimp only
  refine ⟨fun fail => ?_, same.symm ▸ ok, fun success => ?_⟩
  · rw [entry, fail]; rfl
  · exact ⟨file, entry.trans (ite_eq_left success), same.symm, (ok.mp success).1, app⟩

/-- General lifting of a decoded **compiler** halt to cold execution and to
all data bytes, retaining the very same terminal state and count. -/
structure CompilerRun (img : ByteArray) (data : Artifact.Bytes) (v : RSt) (n : Nat) : Prop where
  seed : image seedCode = .ok img
  boot : ∀ counter, ApplicationBoot (elf img).data.toList (Artifact.codes data) counter 5554 n v
  ram : ∀ m, Corresponds m (initialTarget (Artifact.codes data)) →
    ∃ b, RamHalt (elf img).data.toList (initialTarget (Artifact.codes data)) m 5554 v b n ∧
      Corresponds b v

private theorem byte_bound {data : Artifact.Bytes} : ∀ x ∈ Artifact.codes data, x < 2^32 := by
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.lt_trans b.toNat_lt (by decide : 256 < 2^32)

/-- Unlike a generic window bound, the structural compiler invariant also
rules out the UART alias and every subword access. -/
theorem protected_ram {C s} (h : SafeLink.Protected C Resource.memoryEnd 0 s) :
    ReachableSafe C Resource.memoryEnd 0 s ∧ AvoidsUART C s := by
  refine ⟨fun path read => (h path read).safe, ?_⟩
  intro q u cost i path read
  have ok := h path read
  cases i with
  | basic b =>
    cases b <;> simp only [SafeLink.SafeAt,ramGuard] at ok ⊢ <;>
      first | rfl | contradiction | exact decide_eq_true (.inr ok.1)
  | _ => rfl

theorem self_avoids_uart : AvoidsUART seedCode (initialForm selfText) := by
  obtain ⟨P, ok, len, _⟩ := seed_lowered
  have input : Loaded selfText (initialForm selfText) :=
    ⟨source_nul_free, source_length, initial_text _⟩
  have small : ∀ x ∈ selfText, x < 2^32 := by
    intro x hx
    obtain ⟨ch, _, rfl⟩ := List.mem_map.mp hx
    exact ch.val.toBitVec.isLt
  intro q u c i path read
  exact (protected_ram (admitted_protected NativeLiteral.emit_safe (p := program) input small
    source_parse source_words ok (by rw [len]; decide))).2 path read

private theorem compiler_run {data img v n} (seed : image seedCode = .ok img)
    (high : SafeLink.Protected seedCode Resource.memoryEnd 0 (initialForm (Artifact.codes data)))
    (halt : PayloadHalt (elf img).data.toList (initialTarget (Artifact.codes data)) 5554 v n) :
    CompilerRun img data v n := by
  obtain ⟨xs, ok, len, words⟩ := seed_lowered
  have size : xs.length * 4 ≤ 0xec000 := by rw [len]; decide
  have imageEq := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  have same : img = NativeElf.bootImage (xs.map RInstr.encode) := Except.ok.inj (seed.symm.trans imageEq)
  rw [same] at halt ⊢
  obtain ⟨P, dec, run, stop⟩ := halt
  change decodePayload (compilerImage xs).data.toList = _ at dec
  rw [decode_image ok size] at dec; cases dec
  refine ⟨imageEq, application_boot size run stop (decode_image ok size), ?_⟩
  intro m init
  obtain ⟨safe, guard⟩ := protected_ram high
  have rel := initial_rel (Artifact.codes data) (fun x hx => Nat.lt_trans (byte_bound x hx) (by decide))
  obtain ⟨b, path, final⟩ := realize run (mapped_decoded ok rel safe guard) init
  exact ⟨b, ⟨_, decode_image ok size, path, stop⟩, final⟩

/-- The two uses of ELF decoding concern different programs: the compiler
runs on source bytes; its output is the application the consumer runs. -/
theorem compile_dual {data frame p xs} (span : Artifact.input data = some frame)
    (hp : Front.parse (Artifact.codes data) = some p) (fit : Validated.WordsFit (Artifact.codes data))
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    ∃ img v n, CompilerRun img data v n ∧ Recorded (compile p) (targetMemory GP_VA v) ∧
      Commit (targetMemory GP_VA v) data.length (compilerImage xs).data.toList ∧
      ∀ dir req, Delivered p dir req (targetMemory GP_VA v) data.length := by
  have loaded : Loaded (Artifact.codes data) (initialForm (Artifact.codes data)) :=
    (load_text span ⟨fun _ => 0, fun _ => 0⟩).2
  obtain ⟨img, P, n, v, seed, decode, run, stop, records, _, commit⟩ := compile_recorded span hp fit ok size
  have high : SafeLink.Protected seedCode Resource.memoryEnd 0 (initialForm (Artifact.codes data)) :=
    admitted_protected NativeLiteral.emit_safe loaded byte_bound hp fit ok size
  exact ⟨img, v, n, compiler_run seed high ⟨P, decode, run, stop⟩, records, commit,
    deliver commit (application_correct ok size)⟩

theorem compile_delivered {data frame p xs} (span : Artifact.input data = some frame)
    (hp : Front.parse (Artifact.codes data) = some p) (fit : Validated.WordsFit (Artifact.codes data))
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    ∃ img v n, CompilerRun img data v n ∧
      Commit (targetMemory GP_VA v) data.length (compilerImage xs).data.toList ∧
      ∀ dir req, Delivered p dir req (targetMemory GP_VA v) data.length := by
  obtain ⟨img, v, n, exec, _, commit, post⟩ := compile_dual span hp fit ok size
  exact ⟨img, v, n, exec, commit, post⟩

/-- Snapshot of the Form image by its *actual* cursor. -/
def isaSnapshot (cells : Nat → Nat) : List Nat :=
  (List.range (cells LENW - SelfHost.OUT)).map fun i => cells (SelfHost.OUT + i)

theorem Recorded.snapshot {C m} (r : Recorded C m) : isaSnapshot m = assemble C := by
  rw [isaSnapshot,r.cursor,Nat.add_sub_cancel_left,← assemble_length]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact r.words i hj

theorem Recorded.ram {C b v} (r : Recorded C (targetMemory GP_VA v)) (rel : Corresponds b v) :
    Recorded C (ramCells b) := by
  apply r.transfer
  intro i lo hi
  have low : 0x1200 ≤ LENW := by decide
  have top := Nat.lt_of_le_of_lt hi r.table_lt_elf
  have high : NativeElf.base - 1 < 0x1000000 := by decide
  exact rel i ⟨Nat.lt_trans top high, .inr (Nat.le_trans low lo)⟩

/-- The hosted quotation omits 5120 words. This coincides with the loader's
one-page ELF header and four pages of monitor and page tables. -/
theorem payload_slice {xs : List RInstr} (size : xs.length * 4 ≤ 0xec000) :
    (compilerImage xs).data.toList.drop 0x5000 = words32 (xs.map RInstr.encode) := by
  have payload := NativeLoader.compiler_payload xs size
  unfold NativeLoader.load at payload
  dsimp only at payload
  split at payload <;> try contradiction
  simpa only [Option.map_some, Option.some.injEq,List.drop_drop] using payload

/-- Two artifacts, one final physical RAM, no second compilation. -/
theorem compile_snapshot {data frame p xs} (span : Artifact.input data = some frame)
    (hp : Front.parse (Artifact.codes data) = some p) (fit : Validated.WordsFit (Artifact.codes data))
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    ∃ img v n b, CompilerRun img data v n ∧
      RamHalt (elf img).data.toList (initialTarget (Artifact.codes data))
        (snapshot (Artifact.framed data)) 5554 v b n ∧
      Corresponds b v ∧ Recorded (compile p) (ramCells b) ∧
      Commit (ramCells b) data.length (compilerImage xs).data.toList := by
  obtain ⟨img, v, n, exec, records, commit, _⟩ := compile_dual span hp fit ok size
  have init := injected_entry (framed_injected data) (fun x hx =>
    Nat.lt_trans (byte_bound x hx) (by decide))
  obtain ⟨b, ram, rel⟩ := exec.ram _ init
  exact ⟨img, v, n, b, exec, ram, rel, records.ram rel, commit.ram rel⟩

/-- Start at a successful regular-file read. The compiler starts on exactly
the observed bytes in an otherwise cleared mapped data window. No assumption
is made on the final snapshot. Both the reference extractor and the host
select the very same application. -/
theorem read_build_run {o cs p xs} (source : HostFile.source o = some cs)
    (hp : Front.parse cs = some p) (fit : Validated.WordsFit cs)
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    ∃ img v n b, CompilerRun img o.contents v n ∧
      RamHalt (elf img).data.toList (initialTarget cs) (snapshot (Artifact.framed o.contents)) 5554 v b n ∧
      NativeFileProtocol.extract (ramCells b) o.contents.length = some (compilerImage xs).data.toList ∧
      HostFile.candidate (ramCells b) o.contents.length = some (compilerImage xs).data.toList ∧
      ∀ dir req, Delivered p dir req (ramCells b) o.contents.length := by
  obtain ⟨rfl, span⟩ := HostFile.source_exact source
  obtain ⟨img, v, n, b, exec, ram, _, _, posted⟩ := compile_snapshot span hp fit ok size
  exact ⟨img, v, n, b, exec, ram, posted.extract, HostFile.candidate_exact.mpr posted.valid,
    deliver posted (application_correct ok size)⟩

private theorem cleared_install {cells : Nat → Nat} (zero : cells LENW = 0) (size dir req) :
    HostFile.install dir req cells size = (false, dir) := by
  have no : HostFile.candidate cells size = none := by
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro file found
    have low := (HostFile.candidate_exact.mp found).1.1
    rw [zero] at low
    exact (by decide : ¬SelfHost.OUT ≤ 0) low
  rw [HostFile.install, no]

/-- All rejected programs, not only frontend failures, reach the actual
ECALL with the publication cursor cleared. -/
theorem failure_delivered {data frame} (span : Artifact.input data = some frame)
    (bad : ¬Compiles (Artifact.codes data)) :
    ∃ img v n, CompilerRun img data v n ∧ targetMemory GP_VA v (NativeElf.base-1) = 0 ∧
      (¬Admitted (Artifact.codes data) → targetMemory GP_VA v LENW = 0) := by
  have loaded : Loaded (Artifact.codes data) (initialForm (Artifact.codes data)) :=
    (load_text span ⟨fun _ => 0, fun _ => 0⟩).2
  obtain ⟨high,u,_,trace,zero,form⟩ := compile_failure loaded byte_bound bad
  have init := initial_rel (Artifact.codes data) (fun x h => Nat.lt_trans (byte_bound x h) (by decide))
  obtain ⟨_,n,P,v,_,_,_,ok,_,run,rel,stop⟩ := seed_fetched_correct trace (protected_ram high).1 init
  have normal (C : List Instr) (nz : usesZeroTemp C = false) : Reloc.program C = lowerA C := by
    rw [Reloc.program_eq,lowerProgram,nz]; rfl
  obtain ⟨xs,ox,len,words⟩ := seed_lowered
  rw [normal _ seed_ordinary,ox] at ok
  cases ok
  have seed := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  have obs : PayloadHalt (compilerImage P).data.toList (initialTarget (Artifact.codes data)) 5554 v n :=
    ⟨_, decode_image ox (by rw [len]; decide), decoded_steps run, fetch_map_ecall stop⟩
  exact ⟨_,v,n,compiler_run seed high obs,(rel.mem _ (by decide)).trans zero,
    fun no => (rel.mem _ (by decide)).trans (form no)⟩

/-- An ECALL from a rejected compilation is not a successful build. Neither
an accepting proof callback nor arbitrary prior output can bypass the zero
cursors. The branch returns before creating even a temporary sibling. -/
theorem reject_delivered {data frame} (span : Artifact.input data = some frame)
    (bad : ¬Admitted (Artifact.codes data)) :
    ∃ img v n, CompilerRun img data v n ∧ targetMemory GP_VA v LENW = 0 ∧
      targetMemory GP_VA v (NativeElf.base - 1) = 0 ∧
      ∀ dir req, HostFile.install dir req (targetMemory GP_VA v) data.length = (false, dir) := by
  have fail : ¬Compiles (Artifact.codes data) := by
    rintro ⟨_,parsed,fit,_⟩
    exact bad ⟨by rw [parsed]; rfl,fit⟩
  obtain ⟨img,v,n,run,zero,form⟩ := failure_delivered span fail
  exact ⟨img,v,n,run,form bad,zero,cleared_install (form bad) data.length⟩

/-- The failure cursor is read back from physical memory. In particular an
arbitrary directory, reference and proof callback cannot revive the old ELF. -/
theorem reject_snapshot {data frame} (span : Artifact.input data = some frame)
    (bad : ¬Admitted (Artifact.codes data)) :
    ∃ img v n b, CompilerRun img data v n ∧
      RamHalt (elf img).data.toList (initialTarget (Artifact.codes data))
        (snapshot (Artifact.framed data)) 5554 v b n ∧
      ramCells b LENW = 0 ∧ ramCells b (NativeElf.base - 1) = 0 ∧
      ∀ dir req, HostFile.install dir req (ramCells b) data.length = (false, dir) := by
  obtain ⟨img, v, n, exec, cleared, failed, _⟩ := reject_delivered span bad
  have init := injected_entry (framed_injected data) (fun x hx =>
    Nat.lt_trans (byte_bound x hx) (by decide))
  obtain ⟨b, ram, rel⟩ := exec.ram _ init
  have zero : ramCells b LENW = 0 := (rel LENW (by unfold NativeMapping.Mapped; decide)).trans cleared
  refine ⟨img,v,n,b,exec,ram,zero,(rel _ (by unfold NativeMapping.Mapped; decide)).trans failed,?_⟩
  exact cleared_install zero data.length

end FormLang.Stage2.NativeBootstrap
