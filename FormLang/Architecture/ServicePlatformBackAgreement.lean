import FormLang.Architecture.ServicePlatformSecond

namespace FormLang.Architecture.ServicePlatformBackAgreement
open Backend.X64 Backend.X64ShippedAccept BootByteWalk BootCallSite
open Sys.X86Trap (St)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServiceLoaderTrace (QuotaKey)

structure Compared (v z' : XSt) : Prop where
  selected : v.r 0 = (reload service z').r 0
  pc : nextPC service z' = 0x100337
  slot : word (byte v) 0x113000 = (reload service z').m.mem 0x113000
  frame : ∀ j, j < 22 → word (byte v) (0x116f50+8*j) = (reload service z').m.mem (0x116f50+8*j)
  ledger : ∀ a, QuotaKey a → a%8 = 0 → word (byte v) a = (reload service z').m.mem a
  retained : BootRestore.Retained false (reload service z') (ServicePlatformFirstData.replace v (byte v))

/-- Both dispatchers belong to the same paired continuation. -/
def Agrees {B lsr} (p : ServiceRun.Pair staged B lsr) (code : ByteArray) (x : XSt) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (o : Output) (e : Event) (w : XSt)
    (q : Output) (d : Event) (v : XSt) :=
  ∃ irq y z u x' y' z' w' t,
    ServicePlatformPeerEntry.Linked p code x scratch gf retire o e w q irq y z u x' y' z' w' t ∧
    ServicePlatformIntObserve.MatchAt true (d.kernel q.cpu) x' ∧ Compared v z'

theorem agree {ram x scratch gf retire B lsr o e w q d v} {p : ServiceRun.Pair staged B lsr}
    (r : ServicePlatformSecond.Delivered ram x scratch gf retire p o e w q d)
    (s : ServicePlatformYieldDispatch.Dispatched q d v true)
    (saved : ∀ j, j < 22 → word (byte v) (0x10cf50+8*j) = word (byte w) (0x10cf50+8*j))
    (pad : Bytes) : Agrees p (ServicePlatformSnapshot.image ram pad) x scratch gf retire o e w q d v := by
  obtain ⟨irq,y,z,u,x',y',z',w',t,link,m⟩ := r.agree pad
  refine ⟨irq,y,z,u,x',y',z',w',t,link,m,?_⟩
  obtain ⟨_,_,first,tail,cmp,_⟩ := link
  have second := tail.2.2.2.1
  refine ⟨s.selected.trans second.selected.symm, second.branch, ?_, ?_, ?_, ?_⟩
  · exact (s.aligned _ rfl).trans (s.image.slot.trans second.published.symm)
  · intro j hj
    exact (s.aligned _ (by omega)).trans
      (ServicePlatformYieldMatch.frame_at true second m s.image.pushed s.fields_at j hj)
  · intro a key al
    have paid := ServicePlatformYieldPaid.paid_at true r.quota r.held s.untouched
    exact (paid.1 a key al).trans ((second.quota a key).trans (first.quota a key)).symm
  · intro j hj
    have lt : j < 22 := by omega
    exact (saved j lt).trans ((cmp.frame j lt).trans (second.peer j hj).symm)

#print axioms agree
end FormLang.Architecture.ServicePlatformBackAgreement
