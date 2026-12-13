import FormLang.Stage2.ResourceStack
import FormLang.Stage2.Bootstrap
import FormLang.Stage2.NativePass

/-! The normal text-to-image block immediately after validation. We assume the
range and framing checks, not the existence of a serialized image in RAM. -/
namespace FormLang.Stage2.Resource
open Isa Front SelfHost SelfHost.Stage1

/-- Both transport caps and the next pass's record count guard follow from
text admission alone. The table may reuse scratch after the work loop, not
live source or output words. This is a record limit, not an ELF size claim. -/
theorem handoff {cs : List Nat} {s : Stmt} (hp : parse cs = some s)
    (hlen : cs.length ≤ maxText) :
    0 < (ser s).length ∧ (ser s).length ≤ 5 * cs.length ∧
    (assemble (compile s)).length % 4 = 0 ∧
    (assemble (compile s)).length ≤ 4 * NativePass.maxRecords ∧
    OUT + (assemble (compile s)).length ≤ NativePass.table ∧
    NativePass.table + (compile s).length < NativePass.elf - 1 ∧
    NativePass.payload + 8 * (compile s).length + 1 ≤ memoryEnd := by
  obtain ⟨_,code,serial⟩ := parse_bounds hp
  have lim : maxText ≤ NativePass.maxRecords := by decide
  obtain ⟨table,elf,cap⟩ := NativePass.layout
  rw [assemble_length]
  refine ⟨?_,serial,?_,?_,?_,?_,?_⟩
  · cases s <;> simp [ser]
  all_goals unfold memoryEnd at * <;> omega

/-- Real compiler entry from the terminated text in RAM. `Build` pins the
checked execution to the stage1 call between the generated frontend and the
publication store. The fetched result and all its words meet transport bounds.
Validation itself and the subsequent native translation are separate blocks. -/
theorem pipeline_checked {cs : List Nat} {s : Stmt} (hp : parse cs = some s)
    (hw : Validated.WordsFit cs) (hlen : cs.length ≤ maxText) (hz : ∀ c ∈ cs, c ≠ 0)
    (st : MSt) (hin : At st.mem TXT (cs ++ [0])) (base : Nat) :
    Layout cs s ∧ (∀ w ∈ assemble (compile s), w < 2^64) ∧
    ∃ mid y out cf cl cost,
      Eval (Sys.gen SysValidate.checkedFrontend) st mid cf ∧ mid.regs 23 = 0 ∧
      At mid.mem IN (ser s) ∧ Build s stage1 mid y ∧ Eval recordLen y out cl ∧
      StepsF (fetchW (loadImg st.mem base (assemble (compile pipeline))) base (compile pipeline).length)
        0 st (compile pipeline).length out cost ∧
      At out.mem OUT (assemble (compile s)) ∧ out.mem LENW = OUT + (assemble (compile s)).length ∧
      out.mem LENW ≤ OUT + 4 * cs.length ∧ (out.mem LENW - OUT) % 4 = 0 := by
  have bounds := layout hp hlen
  obtain ⟨mid,cf,ef,ok,hs⟩ := SysValidate.checkedFrontend_accept cs s hp hz st hin bounds.text
  obtain ⟨y,build,atOut,ptr⟩ := stage1_checked s mid hs
  obtain ⟨_,es⟩ := build.eval
  obtain ⟨cl,el⟩ := lrun_runs recordLen rfl y
  have e : ∃ c, Eval pipeline st (lrun recordLen y) c := by
    rw [pipeline_code]
    rw [SysValidate.checkedFrontend_gen] at ef
    exact ⟨_,.seq ef (.ifz_z ok (.seq es el))⟩
  obtain ⟨cost,run⟩ := e
  have cursor : (lrun recordLen y).mem LENW = OUT + (assemble (compile s)).length := by
    simp [recordLen,lrun,execB,upd_apply,ptr]
  refine ⟨bounds,image_words hp hw hlen,mid,y,_,cf,cl,cost,ef,ok,hs,build,el,
    source_to_binary run base,?_,cursor,?_,?_⟩
  · intro i hi
    have ne : OUT + i ≠ LENW := by unfold LENW OUT; omega
    simpa [recordLen,lrun,execB,upd_apply,ne] using atOut i hi
  · rw [cursor]; exact Nat.add_le_add_left bounds.publication _
  · rw [cursor, Nat.add_sub_cancel_left, assemble_length]; omega

end FormLang.Stage2.Resource
