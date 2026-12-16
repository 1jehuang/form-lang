import FormLang.Stage2.LinuxExecCompiler
import FormLang.Stage2.LinuxExecCheckers

/-! Verified Linux guest calls. `verified_execute` covers all 13 no-port
modules for arbitrary inputs and record fuel. `verified_logic` and
`verified_affine` give complete checker calls. `verified_stage` below runs
the x86 compiler to the Form image for all 37 shipped sources, including
host sources as *input*. `verified_self` runs it through ELF production.

These start after the private CALL with immutable executable bytes and a
stable, disjoint, permitted translation of stack and guest RAM. They do
not verify the launcher, staging, host commands, hardware implementation,
OS, checkout provenance or the named assembler implementation. -/
namespace FormLang.Stage2.LinuxExec
open Artifact (Bytes)
open LinuxSeed NativeBootstrap SelfHost
open Isa (compile assemble)
open Backend.Rv64 (image elf)

variable {bs : Bytes} {src : Source}

/-- The exact Sys byte stream actually given to slot 7. Named files go
through the independent named-control translation, not the raw Sys parser. -/
private theorem stage_input {m} (made : src.Produces m) :
    ∃ cs p, src.Text cs ∧ Front.parse cs = some p ∧ Validated.WordsFit cs ∧
      m.code = compile p ∧ (∀ v ∈ cs, v ≠ 0) ∧ cs.length ≤ Resource.maxText ∧
      ∀ v ∈ cs, v < 2^32 := by
  have spec := made.2
  unfold Source.Text
  split at spec
  · rename_i named
    obtain ⟨p,ok,eq⟩ := spec
    obtain ⟨_,_,data,span⟩ := NamedScalar.framed ok.2.output
    refine ⟨NamedScalar.sysA p.code, .asm p.code, ?_, NamedScalar.parse_sysA _,
      NamedControl.sysA_words ok.lowered,eq,?_,ok.2.output,?_⟩
    · rw [ite_eq_left named]; exact NamedControl.translate_iff.mpr ⟨p,ok,rfl⟩
    · rw [← data]; exact (load_text span ⟨fun _ => 0,fun _ => 0⟩).2.1
    · rw [← data]; intro v hv
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      exact Nat.lt_trans b.toNat_lt (by decide)
  · rename_i plain
    obtain ⟨_,span,words,p,parse,eq⟩ := spec
    exact ⟨src.stripped,p,by rw [ite_eq_right plain],parse,words,eq,
      fun v hv => Nat.ne_of_gt (span.2.2 v hv).1,span.2.1,
      fun v hv => Nat.lt_of_le_of_lt (span.2.2 v hv).2 (by decide)⟩

/-- From any one of the shipped sources to exactly its stage slice, now
by *individual x86 instructions fetched from the same verified seed*.
The call stops at the compiler's first backend instruction, not at RET. -/
theorem verified_stage (ok : verify bs = true) (listed : src ∈ sources) :
    ∃ b pre m cs, decode bs = some b ∧ src.Produces m ∧ Embedded bs b pre m ∧ src.Text cs ∧
      ∀ {w x}, Entry w x → At (view w x).mem Front.TXT (cs ++ [0]) →
        ∃ start n y t, address bs 7 = some (imageBase+start) ∧
          Steps bs w.env start x (place start entryPC) y n ∧ Rel w x t y ∧
          (view w y).mem LENW = OUT + 4*m.code.length ∧
          At (view w y).mem OUT (assemble m.code) ∧ (view w y).mem (NativeElf.base-1) = 0 ∧
          Artifact.dump (view w y).mem ((view w y).mem LENW - OUT) =
            slice (bytes b.frame) (8*(inputOffset pre+2)) (32*m.code.length) := by
  obtain ⟨b,shipped,file⟩ := verify_iff.mp ok
  obtain ⟨m,mem,made⟩ := shipped.built.produces listed
  obtain ⟨pre,_,order⟩ := List.append_of_mem mem
  have embed := embedded file order
  obtain ⟨cs,p,text,parsed,fit,eq,nz,len,small⟩ := stage_input made
  refine ⟨b,pre,m,cs,file,made,embed,text,?_⟩
  intro w x entry input
  obtain ⟨start,n,y,t,addr,exec,post,data,cursor,clear⟩ :=
    verified_frontend ok entry ⟨nz,len,input⟩ small parsed fit
  rw [← eq] at data cursor
  refine ⟨start,n,y,t,addr,exec,post,by rw [cursor,Isa.assemble_length],data,clear,?_⟩
  rw [cursor, Nat.add_sub_cancel_left, Artifact.dump_exact data, embed.stage]
  rfl

/-- On the canonical printed compiler text slot 7 returns a host candidate
identical to the independent RV64 image builder's ELF of the very same
Form program. No equality of Linux and RV64 executable bytes is claimed. -/
theorem verified_self {w x} (ok : verify bs = true) (entry : Entry w x)
    (input : At (view w x).mem Front.TXT (selfText ++ [0])) :
    ∃ img start n y t, image seedCode = .ok img ∧ address bs 7 = some (imageBase+start) ∧
      Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      Recorded seedCode (view w y).mem ∧
      HostFile.candidate (view w y).mem selfText.length = some (elf img).data.toList := by
  have loaded : Loaded selfText (view w x) := ⟨source_nul_free,source_length,input⟩
  have small : ∀ c ∈ selfText, c < 2^32 := by
    intro c hc
    obtain ⟨ch,_,rfl⟩ := List.mem_map.mp hc
    exact ch.val.toBitVec.isLt
  obtain ⟨code,lower,len,words⟩ := seed_lowered
  obtain ⟨start,n,y,t,addr,exec,post,records,_,candidate⟩ :=
    verified_compile (p := program) ok entry loaded small source_parse source_words lower (by rw [len]; decide)
  have img := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  exact ⟨_,start,n,y,t,img,addr,exec,post,records,candidate⟩

end FormLang.Stage2.LinuxExec
