import FormLang.Architecture.ServicePlatformInitABI
import FormLang.Architecture.ServicePlatformInitEntry

namespace FormLang.Architecture.ServicePlatformInitReturn
open Backend.X64 Backend.X64ShippedAccept ServicePlatformInitABI

/-- Undo caller alignment before reading the outer return address. -/
def exiting (x : XSt) := (flags x false false).set RSP (x.r RSP + 8)

def out (x : XSt) := ServicePlatformInitABI.back (exiting x)

structure Ended (ram : BootByteWalk.Bytes) (x : XSt) : Prop where
  target : Guest.RetAccess.destination (exiting x) = some 0x10011b
  sp : (out x).r RSP = BootInterrupt.frame false
  ready : ServiceEntry.Ready staged (out x).m.mem
  slots : ∀ i, (out x).m.mem (8*BootPair.slot i) = BootPair.token i
  retained : ∀ i, BootRestore.Retained i (ServiceLoader.state staged ram) (out x)
  mem : (out x).m.mem = x.m.mem

theorem finish {initial ram : BootByteWalk.Bytes} {t x : XSt} {m}
    (h : ServicePlatform.Handoff initial ram) (pc : t.m.mem 0x10cf48 = 0x10011b)
    (keep : ∀ a, ServicePlatformInitEntry.Protected a → t.m.mem a = BootByteWalk.word ram a)
    (s : State x m) (f : Frame t x) : Ended ram x := by
  have rsp : (exiting x).r RSP = 0x10cf48 := by
    change x.r RSP + 8 = _
    rw [s.sp]
  have hit : Dispatch.Low.Hit (exiting x).m 0x10cf48 false :=
    s.stack _ (by decide) (by decide) false
  have target : Guest.RetAccess.destination (exiting x) = some 0x10011b := by
    rw [Guest.RetAccess.destination, rsp, Dispatch.Low.translate hit]
    exact congrArg some ((f 0x10cf48 (by unfold Keep; decide)).trans pc)
  have same (a) (ha : ServicePlatformInitEntry.Protected a) :
      (out x).m.mem a = BootByteWalk.word ram a := by
    refine Eq.trans (f a ?_) (keep a ha)
    unfold Keep
    unfold ServicePlatformInitEntry.Protected at ha
    omega
  obtain ⟨ready, slots, retained⟩ := ServicePlatformInitEntry.handoff (z := out x) h same
  refine ⟨target, ?_, ready, slots, retained, rfl⟩
  change (exiting x).r RSP + 8 = _
  rw [rsp, ServicePlatformInitEntry.frame_false]

end FormLang.Architecture.ServicePlatformInitReturn
