import FormLang.Architecture.ServicePlatformInitFetch

/-! Physical byte view for instruction walks between projected startup steps.
The low identity leaf of either root can mark exactly three entry bytes. The
word-state projection does not itself record these fetch-side A bits. -/
namespace FormLang.Architecture.ServicePlatformStepMemory
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformInitBytes

/-- Every byte except the six first bytes of the two low entry chains. -/
def Outside (a : Nat) := ∀ (t : Tenant) (l : Nat), l < 3 → a ≠ root t * 4096 + 4096*l

structure Agrees (m : Bytes) (x : XSt) : Prop where
  valid : ServicePlatformAccess.Valid m
  outside : ∀ a, Outside a → m a = byte x a

/-- Overlay only changed data bytes on the result of fetching the instruction.
An unchanged projected word must not roll back an earlier accessed bit. -/
def store (x y : XSt) (m : Bytes) : Bytes :=
  fun a => if byte x a = byte y a then m a else byte y a

end FormLang.Architecture.ServicePlatformStepMemory
