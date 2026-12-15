import FormLang.Architecture.ServicePlatformSettleDispatch
import FormLang.Architecture.ServicePlatformSettleSaved
import FormLang.Architecture.ServicePlatformSettleOutside
import FormLang.Architecture.ServicePlatformSettleWipe
import FormLang.Architecture.ServicePlatformSelected

namespace FormLang.Architecture.ServicePlatformPaidSelect

theorem selectPeer {lsr ram x w u s m gf a t j y v z r f g}
    (d : ServicePlatformExitGate.Delivered ram x w u s m gf a)
    (one : ServicePlatformSettleDispatch.Sent lsr a.ram (ServicePlatformExitGate.handler s a)
      t j false y v z r f g) : ServicePlatformSelected.Selected w a z :=
  ⟨ServicePlatformSettleSaved.root d one, one.selected, one.dead,
    fun k hk => ServicePlatformSettleWipe.clean one k hk,
    fun k hk => (ServicePlatformSettleWipe.table one k hk).trans (d.safe.peer k hk),
    ServicePlatformSettleSaved.saved d one, ServicePlatformSettleOutside.byteA one⟩

#print axioms selectPeer
end FormLang.Architecture.ServicePlatformPaidSelect
