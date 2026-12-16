import FormLang.Stage2.ProofExecution

/-! Wrapping affine laws for the installed scalar ELF. The source replay is
the verifier of `ProofGate`, not an assumption that a parser guest or the
host implemented that verifier. The application uses the sequential RAM,
boot and device models of `NativeTrapRun`. Its output register is sampled
at ECALL, before the monitor uses the registers to report retirement. -/
namespace FormLang.Stage2.ProofGate
open Isa Backend.Rv64 NativeBootstrap ProofSource NativePhysical NativeTrapRun
open AffineCheck (Bank Matches Op rhs)

private def RegisterOnly : RInstr → Prop
  | .ld .. | .sd .. => False
  | _ => True

private theorem li_registers (rd fuel : Nat) (v : Int) :
    ∀ i ∈ liS rd fuel v, RegisterOnly i := by
  induction fuel generalizing v with
  | zero => simp [liS]
  | succ fuel ih =>
    rw [liS]
    split
    · simp [RegisterOnly]
    split
    · dsimp only; split <;> simp [RegisterOnly]
    · dsimp only
      rw [List.forall_mem_append]
      exact ⟨ih _, by split <;> simp [RegisterOnly]⟩

private theorem lower_registers {C pc xs} {code : List Op}
    (ok : lowerFrom C pc (code.map Op.instr) = .ok xs) : ∀ i ∈ xs, RegisterOnly i := by
  induction code generalizing pc xs with
  | nil => cases ok; simp [RegisterOnly]
  | cons op code ih =>
    rw [List.map_cons, lowerFrom] at ok
    obtain ⟨chunk, head, rest⟩ := bind_ok ok
    obtain ⟨tail, next, eq⟩ := bind_ok rest
    cases eq
    refine List.forall_mem_append.mpr ⟨?_, ih next⟩
    cases op <;> simp only [Op.instr, lowerI, lowerUsing] at head
    · rw [(lowerB_li head).2.2]; exact li_registers _ _ _
    · rw [(lowerB_add head).2.2.2]; simp [RegisterOnly]

/-- No correspondence between RAM and the word shadow is needed. Each
decoded instruction, even a sign-normalized LUI, leaves RAM unchanged. -/
theorem affine_ram {code : List Op} {xs pc s q v n}
    (ok : lowerA (code.map Op.instr) = .ok xs)
    (path : RSteps (xs.map NativeDecode.canonical) pc s q v n) (m : Bytes) :
    RamRun (xs.map NativeDecode.canonical) pc s m q v m n := by
  have only : ∀ i ∈ xs.map NativeDecode.canonical, RegisterOnly i := by
    intro i hi
    obtain ⟨j, mem, rfl⟩ := List.mem_map.mp hi
    have original := lower_registers (code := code) (C := code.map Op.instr) (pc := 0) ok j mem
    cases j <;> try exact original
    rw [NativeDecode.canonical]; split <;> trivial
  induction path with
  | refl => exact .refl
  | @step pc s i _ _ _ _ read next _ ih =>
    have reg : RegisterOnly i := by
      unfold fetchR at read
      split at read
      · exact only i (List.mem_of_getElem? read)
      · contradiction
    refine .step read next ?_ ih
    cases i <;> first | contradiction | exact ⟨rfl, rfl⟩

/-- `n` is both the exact payload retirement count and the index of the
last word. The same decoded payload supports arbitrary matching banks and
the zero bank established by cold boot. Neither requires a bound on sums. -/
structure AffineExecution (xs : List RInstr) (file : Artifact.Bytes)
    (f : AffineCheck.Frame) (n : Nat) : Prop where
  lower : lowerA (f.code.map Op.instr) = .ok xs
  emitted : Reloc.words (f.code.map Op.instr) = .ok (xs.map RInstr.encode)
  read : payloadWords file = some (xs.map RInstr.encode)
  decoded : decodePayload file = some (xs.map NativeDecode.canonical)
  length : xs.length = n + 1
  halt : fetchR (xs.map NativeDecode.canonical) n = some .ecall
  run : ∀ (x : Bank) (s : RSt), Matches x s → ∃ v,
    v.rd (5 + f.out.val) = (rhs f.terms x).toNat ∧
    RSteps (xs.map NativeDecode.canonical) 0 s n v n ∧
    ∀ m, RamRun (xs.map NativeDecode.canonical) 0 s m n v m n
  cold : ∀ text, ∃ v,
    v.rd (5 + f.out.val) = (rhs f.terms (fun _ => 0)).toNat ∧
    ∀ counter, ApplicationBoot file text counter n n v ∧
      ∀ m world, Reliable world → ∃ final, Live world file text m counter n n v (place file m) final

private theorem zero_bank (text) : Matches (fun _ => 0) (initialTarget text) := by
  intro i
  simp [initialTarget, RSt.rd, GP, show 5 + i.val ≠ 3 by omega]

/-- Decode the exact ISA, identify the compiler's lowering and read that
lowering back from the ELF. The affine checker covers modular arithmetic,
so this does not pass through the scalar natural-number safety theorem. -/
theorem affine_execution {line C xs} (accepted : AffineSource.accept line (assemble C) = true)
    (lower : lowerA C = .ok xs) (fits : xs.length * 4 ≤ 0xec000) :
    ∃ f n, AffineSource.Source line (assemble C) f ∧ C = f.code.map Op.instr ∧
      AffineExecution xs (compilerImage xs).data.toList f n := by
  obtain ⟨f, source, isa, body, ok, words, sim⟩ := AffineSource.accepted_rv64 accepted
  have code := Option.some.inj ((Isa.decode_assemble C).symm.trans isa)
  subst C
  cases Except.ok.inj (lower.symm.trans ok)
  let P := body ++ [RInstr.ecall]
  have decoded := decode_image ok fits
  have halt : fetchR (P.map NativeDecode.canonical) body.length = some .ecall :=
    fetch_map_ecall (by simp [P, fetchR])
  have run (x : Bank) (s : RSt) (input : Matches x s) : ∃ v : RSt,
      v.rd (5 + f.out.val) = (rhs f.terms x).toNat ∧
      RSteps (P.map NativeDecode.canonical) 0 s body.length v body.length ∧
      ∀ m, RamRun (P.map NativeDecode.canonical) 0 s m body.length v m body.length := by
    obtain ⟨v, path, result⟩ := sim x s input
    exact ⟨v, result, decoded_steps path, affine_ram ok (decoded_steps path)⟩
  refine ⟨f, body.length, source, rfl, ok, words, reload ok fits, decoded, by simp, halt, run, ?_⟩
  intro text
  obtain ⟨v, result, path, ram⟩ := run _ _ (zero_bank text)
  refine ⟨v, result, ?_⟩
  intro counter
  have booted := application_boot fits path halt decoded counter
  exact ⟨booted, fun m world hw => booted.live (image_fits fits) ⟨_, decoded, ram _, halt⟩ hw⟩

/-- Every halt of the installed bytes has the same result, not only the
forward witness. The entry RAM can be inconsistent with the word shadow. -/
theorem AffineExecution.reflect {xs file f n x s m pc v b k} (law : AffineExecution xs file f n)
    (input : Matches x s) (done : RamHalt file s m pc v b k) :
    pc = n ∧ k = n ∧ b = m ∧ v.rd (5 + f.out.val) = (rhs f.terms x).toNat := by
  obtain ⟨P, dec, path, stop⟩ := done
  rw [law.decoded] at dec
  cases dec
  obtain ⟨w, result, _, ram⟩ := law.run x s input
  obtain ⟨count, index, regs, bytes⟩ := path.unique_halted (ram m) stop law.halt
  exact ⟨index, count, bytes, by rw [regs, result]⟩

/-- Even before device acceptance, any completed monitor trace preserves
the data region and reports a payload with the zero-bank result at ECALL. -/
theorem AffineExecution.reflect_trace {xs file f n route text m counter pc k v b final}
    (law : AffineExecution xs file f n) (trace : Trace route file text m counter pc k v b final) :
    pc = n ∧ k = n ∧ b = place file m ∧
      v.rd (5 + f.out.val) = (rhs f.terms (fun _ => 0)).toNat ∧
      ∀ a, DATA_PA ≤ a → final a = m a := by
  obtain ⟨index, count, bytes, result⟩ := law.reflect (zero_bank text) trace.payload
  refine ⟨Int.ofNat_inj.mp index, count, bytes, result, ?_⟩
  intro a lo
  rw [trace.frame a (.inr (Nat.le_trans (by decide) lo)), bytes]
  exact place_outside trace.fits (.inr (Nat.le_trans (by decide) lo))

/-- All affine declarations, not just a selected passing job, describe
this one ISA and this one file. The frame comes from the actual replay. -/
def AffineClaims (p : Plan) (ast : Stmt) (xs : List RInstr) (t : Transcript)
    (file : Artifact.Bytes) : Prop :=
  ∀ d ∈ p.source.decls, d.rule = .affine → ∃ f n,
    AffineSource.Source d.line (assemble (compile ast)) f ∧ f.words ∈ t.affine ∧
    compile ast = f.code.map Op.instr ∧ AffineExecution xs file f n

variable {large : Bool} {files : Files} {p : Plan} {ast : Stmt} {xs : List RInstr} {t : Transcript}

/-- The verifier's own payload span suffices for the ELF bound. Parsing
uniqueness identifies the frame used in the proof with the supplied one. -/
theorem Passed.affine_claims (pass : Passed large p (expected p ast xs) t)
    (lower : lowerA (compile ast) = .ok xs) :
    AffineClaims p ast xs t (compilerImage xs).data.toList := by
  have cap : (xs.map RInstr.encode).length ≤ 241664 := pass.spans.2.2
  rw [List.length_map] at cap
  intro d mem rule
  obtain ⟨accepted, g, parsed, frame⟩ := pass.equation mem rule
  obtain ⟨f, n, source, code, law⟩ := affine_execution accepted lower (by omega)
  have same : f = g := Option.some.inj (((AffineSource.parse_iff ..).mpr source).symm.trans
    ((AffineSource.parse_iff ..).mpr parsed))
  exact ⟨f, n, source, same.symm ▸ frame, code, law⟩

/-- Select the file at the requested name, even if the old directory
already contained another file there. No successful replay is assumed. -/
theorem Outcome.affine {m size dir req} (post : Outcome large files p ast xs m size t dir req)
    (lower : lowerA (compile ast) = .ok xs) (yes : (publish large files t dir req m size).1 = true) :
    ∃ file, (publish large files t dir req m size).2 req.name = some file ∧
      file = (compilerImage xs).data.toList ∧ HostFile.Accepted dir req file ∧
      payloadWords file = some (view p m).payload ∧ AffineClaims p ast xs t file := by
  obtain ⟨pass, service⟩ := post.success.mp yes
  obtain ⟨file, entry, rfl, _, payload, _⟩ := post.consume yes
  exact ⟨_, entry, rfl, service, payload, pass.affine_claims lower⟩

/-- One compiler run, independent of the transcript and host requests.
After its monitor, every successful publication carries the affine laws
for the very bytes installed. Application counters, data RAM and reliable
worlds in `AffineExecution.cold` remain independent of this compiler. -/
theorem execute_affine {cs world} (src : From large files p) (input : Selected p cs)
    (parse : Front.parse cs = some ast) (fit : Validated.WordsFit cs)
    (lower : lowerA (compile ast) = .ok xs) (fits : xs.length * 4 ≤ 0xec000)
    (counter : Nat) (hw : Reliable world) :
    ∃ data img v n b final, Artifact.codes data = cs ∧ CompilerRun img data v n ∧
      Live world (elf img).data.toList cs (snapshot (Artifact.framed data))
        counter 5554 n v b final ∧ Corresponds final v ∧
      NativeFileProtocol.extract (ramCells final) cs.length = some (compilerImage xs).data.toList ∧
      ∀ t dir req, Outcome large files p ast xs (ramCells final) cs.length t dir req ∧
        let result := publish large files t dir req (ramCells final) cs.length
        result.1 = true → ∃ file, result.2 req.name = some file ∧
          file = (compilerImage xs).data.toList ∧ HostFile.Accepted dir req file ∧
          payloadWords file = some (view p (ramCells final)).payload ∧ AffineClaims p ast xs t file := by
  obtain ⟨data, img, v, n, b, final, codes, run, live, rel, extract, post⟩ :=
    execute src input parse fit lower fits counter hw
  exact ⟨data, img, v, n, b, final, codes, run, live, rel, extract,
    fun t dir req => ⟨post t dir req, (post t dir req).affine lower⟩⟩

end FormLang.Stage2.ProofGate
