import FormLang.Stage2.WorkSafe
import FormLang.Stage2.StageInitSafe
import FormLang.Stage2.GuardSafe

/-! Safety through the final Form output word and length publication. -/
namespace FormLang.Stage2.StageSafe
open Isa SelfHost SelfHost.Stage1 SafeLink Front Backend.Rv64 NativeBootstrap

theorem stack_slack {cs p} (hp : parse cs = some p) (len : cs.length ≤ Resource.maxText) :
    Resource.stackEnd p + 9 ≤ Resource.memoryEnd := by
  obtain ⟨work,code,input⟩ := Resource.parse_bounds hp
  unfold Resource.maxText at len
  unfold Resource.stackEnd Resource.stackBase Resource.copyBase Resource.memoryEnd IN OUT
  omega

theorem stage_output {cs p} (hp : parse cs = some p) (len : cs.length ≤ Resource.maxText)
    (s : MSt) (input : At s.mem IN (ser p)) :
    ∃ t, Run (stage1 ⨾ recordLen) s t ∧ At t.mem OUT (assemble (compile p)) ∧
      t.mem LENW = OUT + (assemble (compile p)).length := by
  obtain ⟨u,exec,words,stop⟩ := stage1_safe p s input (stack_slack hp len) work_safe
  have publish : OK recordLen u := by
    exact ⟨trivial,show 0x1200 ≤ LENW ∧ LENW < Resource.memoryEnd by decide⟩
  refine ⟨_,.seq exec (.lf rfl publish),?_,?_⟩
  · intro i hi
    have ne : OUT + i ≠ LENW := by unfold LENW OUT; omega
    simpa [recordLen,lrun,execB,upd_apply,ne] using words i hi
  · simp [recordLen,lrun,execB,upd_apply,stop]

def outputPC := stagePC + (compile (stage1 ⨾ recordLen)).length

theorem compiled_safe {cs s p} (input : Loaded cs s) (small : ∀ v ∈ cs, v < 2^32)
    (hp : parse cs = some p) (fit : Validated.WordsFit cs) :
    ∃ t c n, SRun seedCode Resource.memoryEnd 0 s outputPC t c n ∧
      At t.mem OUT (assemble (compile p)) ∧ t.mem LENW = OUT + (assemble (compile p)).length := by
  obtain ⟨mid,_,_,pre,ast,_⟩ := stage1_entered input small hp fit
  obtain ⟨t,run,result⟩ := stage_output hp input.2.1 mid ast
  obtain ⟨_,_,post⟩ := run.link stage1_at
  rw [← Int.natCast_add] at post
  exact ⟨t,_,_,SafeLink.append pre post,result⟩

end FormLang.Stage2.StageSafe
