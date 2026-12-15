import FormLang.Architecture.ServicePlatformOnline
import FormLang.Architecture.ServicePlatformPortHistory
import FormLang.Architecture.ServicePlatformPortUnique

/-! Relate the projected meter's actual event list to the supplied status
stream. The extension used for receipt proofs is hidden beyond the last read. -/
namespace FormLang.Architecture.ServicePlatformPortTrace
open ServicePlatformPortOrder (Ordered)
open ServicePlatformOnline (meter sound)
open BootSerialReturn (thre)
open Backend.X64StagedRun (wire)
open ServicePortLog (writes)

theorem order {w fuel u rs left} (ok : meter w fuel = some ((u,rs),left)) :
    ∃ es, Ordered w.lsr u.reads es ∧ u.log = es ++ [.wr 0xf4 16] ∧ writes es = wire := by
  have c := (sound ok).1.complete
  obtain ⟨_,_,_,_,_,st⟩ := c.stages
  obtain ⟨_,same,warm,_,_,_,_,_,_,d,_⟩ := ServicePlatformPaidTerminal.recover
    c.valid.handoff ServiceModeSwitch.witness ServiceResume.silent st.ran w.gf
  obtain ⟨es,ord,log,output⟩ := ServicePlatformPortHistory.history c.valid.handoff warm d
  refine ⟨es,ServicePlatformPortJoin.transfer ord ?_,log,output⟩
  intro i lt
  rw [same i lt]
  rfl

/-- Only bit 5 at the actually consumed samples matters. No equality is
required of the two memories, input registers, DMA batches or suffixes. -/
theorem same {w z fuel cap u rs left v qs rest}
    (a : meter w fuel = some ((u,rs),left)) (b : meter z cap = some ((v,qs),rest))
    (agree : ∀ i, i < u.reads → (thre (z.lsr i) ↔ thre (w.lsr i))) :
    u.reads = v.reads ∧ u.log = v.log := by
  obtain ⟨_,pa,la,wa⟩ := order a
  obtain ⟨_,pb,lb,wb⟩ := order b
  obtain ⟨rd,log⟩ := ServicePlatformPortUnique.unique
    (ServicePlatformPortJoin.transfer pa agree) pb (wa.trans wb.symm)
  exact ⟨rd,by rw [la,lb,log]⟩

#print axioms order
#print axioms same
end FormLang.Architecture.ServicePlatformPortTrace
