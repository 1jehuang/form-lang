import FormLang.Stage2.NativeCompiledPrefix
import FormLang.Stage2.NativeLinkSafe
import FormLang.Stage2.NativeBasicSafe
import FormLang.Stage2.NativePassSafe
import FormLang.Stage2.NativeElfSafe

/-! Structural arithmetic and data-window safety for native lowering. No
emulation fuel, empty scratch memory, expected output or trace is assumed. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost Backend.Rv64 SafeLink

private theorem linked_blocks (pass reloc pack : Sys.Sys Unit) {s a b t : MSt}
    (first : Block (Sys.gen pass) (save s) a) (ha : a.regs 12 = 0)
    (second : Run (Sys.gen reloc (nextBase pass 16)) a b) (hb : b.regs 12 = 0)
    (last : Run (Sys.gen pack (nextBase reloc (nextBase pass 16))) b t) :
    Block (blockStmt pass reloc pack) s t := by
  have init : Run (.basic (.li 1 (IN-1))) s (execB (.li 1 (IN-1)) s) := .basic trivial
  have store : Run (.basic (.st 1 21)) (execB (.li 1 (IN-1)) s) (save s) :=
    .basic (by decide : 0x1200 ≤ IN-1 ∧ IN-1 < Resource.memoryEnd)
  intro C pc hc
  exact Block.seq init.block (Block.seq store.block (Block.seq first
    (Block.ifz_z (b := .skip) ha (Block.seq second.block (Block.ifz_z (b := .skip) hb last.block))))) hc

theorem backend_safe (lit : NativePass.LiteralSafe) {p : Stmt} {xs : List RInstr}
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000)
    (s : MSt) (ready : Ready p s) : ∃ t, Block body s t := by
  obtain ⟨valid,lt⟩ := admission (C := compile p) (k := 0) (rest := compile p) ok
  have fits : (compile p).length ≤ NativePass.maxRecords := by unfold NativePass.maxRecords; omega
  have normal := ordinary valid
  have words : Reloc.words (compile p) = .ok (xs.map RInstr.encode) := by
    rw [Reloc.words_eq,lower,lowerProgram,ite_eq_right (by simp [normal]),ok]; rfl
  obtain ⟨input,len⟩ := save_input ready
  have ordinaryRun := NativePass.pass_safe lit NativeRuntime.dispatch_safe NativeRuntime.read_safe
    _ valid fits (save s) input len
  obtain ⟨a,first,prepared⟩ := NativePass.linked_pass valid fits input len ordinaryRun
  let pass := NativePass.pass NativeLiteral.emit
  let n := nextBase pass 16
  obtain ⟨b,second,_,cursor,flag,_⟩ := NativeReloc.codegen_safe n prepared fits normal words
  rw [payload_layout.2.1,List.length_map] at cursor
  obtain ⟨t,last⟩ := NativeElf.package_safe b (nextBase NativeBranch.codegen n)
    (by unfold NativeElf.maxWords; omega)
  rw [body_eq]
  exact ⟨t,linked_blocks pass NativeBranch.codegen NativeElf.package first prepared.status second flag last⟩

/-- Run the common safe prefix once. The backend may reject after producing
partial output. Require only its proved postcondition on a ready input. -/
theorem guarded_program {cs s p} (input : Loaded cs s) (small : ∀ v ∈ cs, v < 2^32)
    (hp : Front.parse cs = some p) (fit : Validated.WordsFit cs) {Q : MSt → Prop}
    (back : ∀ u, Ready p u → ∃ t, Block body u t ∧ Q t) : ∃ t, Block program s t ∧ Q t := by
  obtain ⟨v, check, mem, status⟩ := Validated.safe_check cs input.1 small input.2.1 s input.2.2
  obtain ⟨a, scan, data, endPos⟩ := FrontSafe.front_safe hp fit input.1 small input.2.1 v
    (by rw [mem]; exact input.2.2)
  have layout := Resource.layout hp input.2.1
  have fits := Nat.le_trans (Resource.parse_bounds hp).2.1 input.2.1
  obtain ⟨b, guard, flag, kept⟩ := StageSafe.guard_safe p a data endPos
    (Nat.le_trans (Nat.le_of_lt layout.input) (by decide)) (Nat.le_trans fits (by decide))
  obtain ⟨u, stage, words, stop⟩ := StageSafe.stage_output hp input.2.1 b (by rw [kept]; exact data)
  have pipe : Run pipeline v u := by
    rw [pipeline_code]
    exact .seq (.seq scan guard) (.ifz_z flag stage)
  have limit := layout.publication
  have span := input.2.1
  unfold Resource.maxText at span
  have ready := guard_ready words stop (by unfold OUT NativePass.elf; omega)
  obtain ⟨t, backend, post⟩ := back _ ready.1
  have whole : Block program s t := by
    rw [split_program]
    refine Block.seq check.block (Block.seq (Block.ifz_z (status.mpr ⟨by rw [hp]; rfl,fit⟩) pipe.block) ?_)
    exact guard_enter (by rw [stop]; unfold OUT; omega) backend
  exact ⟨_,whole,post⟩

/-- The complete accepted path, including the long branch in the native
pass, executes only above UART. No condition on unused memory or registers. -/
theorem admitted_protected (lit : NativePass.LiteralSafe) {cs s p xs} (input : Loaded cs s)
    (small : ∀ v ∈ cs, v < 2^32) (hp : Front.parse cs = some p) (fit : Validated.WordsFit cs)
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    Protected seedCode Resource.memoryEnd 0 s := by
  obtain ⟨_,whole,_⟩ := guarded_program (Q := fun _ => True) input small hp fit fun u ready => by
    obtain ⟨t,h⟩ := backend_safe lit ok size u ready
    exact ⟨t,h,trivial⟩
  exact whole.protected

/-- A successful fitting ordinary program needs no dynamic precondition. -/
theorem admitted_safe (lit : NativePass.LiteralSafe) {cs s p xs} (input : Loaded cs s)
    (small : ∀ v ∈ cs, v < 2^32) (hp : Front.parse cs = some p) (fit : Validated.WordsFit cs)
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    ReachableSafe seedCode Resource.memoryEnd 0 s := by
  intro q u c i path read
  exact (admitted_protected lit input small hp fit ok size path read).safe

theorem self_safe_of_literal (lit : NativePass.LiteralSafe) :
    ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText) := by
  obtain ⟨P,ok,len,_⟩ := seed_lowered
  have input : Loaded selfText (initialForm selfText) :=
    ⟨source_nul_free,source_length,initial_text _⟩
  intro pc u c i path read
  refine admitted_safe lit (p := program) input ?_ source_parse source_words ok (by rw [len]; decide) path read
  intro x hx
  obtain ⟨ch,_,rfl⟩ := List.mem_map.mp hx
  exact ch.val.toBitVec.isLt

end FormLang.Stage2.NativeBootstrap
