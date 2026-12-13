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
    .basic (by decide : IN-1 < Resource.memoryEnd)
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

private theorem suffix_safe {s t : MSt} (run : Block body s t) :
    ReachableSafe seedCode Resource.memoryEnd entryPC s := by
  have layout : seedCode = compile (entry (compile body).length) ++ compile body := linked
  have loc : CodeAt seedCode entryPC (compile body) := by
    have h := (codeAt_self (compile (entry (compile body).length) ++ compile body)).right
    rw [Int.zero_add] at h
    rw [layout]; exact h
  obtain ⟨_,_,tail⟩ := run loc
  have endPC : (entryPC : Int) + (compile body).length = seedCode.length := by
    rw [layout,List.length_append,Int.natCast_add]; rfl
  rw [endPC] at tail
  intro pc u c i path read
  exact safe_of_halted_run tail (fetch_end _) path read

/-- A successful fitting ordinary program needs no dynamic precondition. -/
theorem admitted_safe (lit : NativePass.LiteralSafe) {cs s p xs} (input : Loaded cs s)
    (small : ∀ v ∈ cs, v < 2^32) (hp : Front.parse cs = some p) (fit : Validated.WordsFit cs)
    (ok : lowerA (compile p) = .ok xs) (size : xs.length * 4 ≤ 0xec000) :
    ReachableSafe seedCode Resource.memoryEnd 0 s := by
  obtain ⟨mid,_,_,_,ready,iff⟩ := entry_safe input small hp fit
  obtain ⟨_,run⟩ := backend_safe lit ok size mid ready
  exact iff.mpr (suffix_safe run)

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
