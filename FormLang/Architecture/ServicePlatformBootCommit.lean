import FormLang.Architecture.ServicePlatformBoot
import FormLang.Architecture.ServicePlatformPaidReply
import FormLang.Architecture.ServicePlatformPaidKeep

namespace FormLang.Architecture.ServicePlatformBootCommit

/-- The accepted oracle determines the release boundary. From that same paid
state, retention and quota safety hold even under a different polling oracle. -/
theorem cuts {w limit u rs} (ok : ServicePlatformBootRun.run w limit = some (u,rs)) :
    ∃ x n l i out r, ServicePlatformBoot.Stages w limit u rs x n l i out ∧
      ServicePlatformPaidRun.run w.start.1 w.scratch w.gf w.lsr w.s w.last w.t 60 n 62 l = some r ∧
      ServicePlatformDoneStep.Path w.lsr (ServicePlatformDoneLive.start r) u i ∧
      (∀ j v, ServicePlatformDoneStep.Path w.lsr (ServicePlatformDoneLive.start r) v j →
        j < i → ServicePlatformTerminalReply.release v = none) ∧
      (∀ oracle v j, ServicePlatformDoneStep.Path oracle (ServicePlatformDoneLive.start r) v j →
        ServicePlatformTerminal.Kept w.start.1 w.s w.last v ∧
        ∀ k, Sys.KBootQuota.Held (ServicePlatformIntQuota.view (ServicePlatformInitBytes.byte v.x)) k 1 true ∧
          BootQuotaChain.NoReplay (ServicePlatformIntQuota.view (ServicePlatformInitBytes.byte v.x)) k) := by
  have boot := ServicePlatformBoot.complete ok
  have h := boot.valid.handoff
  obtain ⟨x,n,l,i,out,st⟩ := boot.stages
  obtain ⟨good,same,_,p,_,_,r,_,_,c,_,_,_,_,_,_,rfl⟩ :=
    ServicePlatformPaidTerminal.recover h ServiceModeSwitch.witness ServiceResume.silent st.ran w.gf
  have paid : ServicePlatformPaidRun.run w.start.1 w.scratch w.gf good w.s w.last w.t 60 n 62 l = some r := by
    rw [c.exact, ite_eq_left ⟨rfl,rfl,rfl,rfl⟩]
  obtain ⟨prior,path⟩ := ServicePlatformPaidTransfer.cut paid c.report.trace (other := w.lsr)
    (fun q lt => (same q lt).symm)
  exact ⟨x,n,l,_,out,r,st,prior,path,
    fun _ _ pre => ServicePlatformPaidReply.earlier h st.ran prior pre,
    fun _ _ _ pre => ServicePlatformPaidKeep.kept h c pre⟩

#print axioms cuts
end FormLang.Architecture.ServicePlatformBootCommit
