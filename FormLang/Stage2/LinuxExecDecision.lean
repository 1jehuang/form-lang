import FormLang.Stage2.LinuxExecCompiler
import FormLang.Stage2.NativeDecision

/-! Unconditional decision of slot 7 on any admissible *input window*.
Acceptance of the text or successful lowering are not required. -/
namespace FormLang.Stage2.LinuxExec
open LinuxSeed NativeBootstrap

theorem verified_decision {bs w x cs} (ok : verify bs = true) (entry : Entry w x)
    (input : Loaded cs (view w x)) (small : ∀ v ∈ cs, v < 2^32) :
    ∃ start n y t, address bs 7 = some (imageBase+start) ∧
      Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      Compilation cs (view w y).mem := by
  by_cases good : Compiles cs
  · obtain ⟨_,_,b⟩ := good.build
    obtain ⟨start,n,y,t,atSlot,run,ret,record,post,_⟩ :=
      verified_compile ok entry input small b.parsed b.fit b.lower b.size
    exact ⟨start,n,y,t,atSlot,run,ret,Compilation.success b record post⟩
  obtain ⟨start,g⟩ := verified_compiler ok
  obtain ⟨_,t,_,src,zero,form⟩ := compile_failure input small good
  obtain ⟨n,y,exec,ret,_⟩ := g.complete src (safe_all input small) entry.rel
  exact ⟨start,n,y,t,g.address,exec,ret,Compilation.failure good
    ((ret.ram _ (by decide)).trans zero) (fun nope => (ret.ram _ (by decide)).trans (form nope))⟩

end FormLang.Stage2.LinuxExec
