import FormLang.Architecture.ServiceResidentFabricDefs
import FormLang.Architecture.ServiceResidentSharedStart

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

private theorem covered {p : Nat}
    (h : (0x1007c8 ≤ p ∧ p < 0x1007cd) ∨ (0x11afcc ≤ p ∧ p < 0x11e433)) :
    Safe (p - p % 8) := by
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

theorem site {pc : Nat} (lo : 0x11e265 ≤ pc) (hi : pc < 0x11e428)
    (m : Bytes) (p : Prime.Mem) : fetch (fill m p) pc = fetch p pc := by
  unfold fetch ServiceLoader.block
  apply congrArg decode
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [Nonce.Shared.fill_safe _ _ _ (covered (p := pc + i.val) (by omega))]

theorem load {p : Nat} (addr : (0x1007c8 ≤ p ∧ p < 0x1007cd) ∨ (0x11b408 ≤ p ∧ p < 0x11b410))
    (m : Bytes) (c : Prime.Mem) : Prime.image (fill m c) p = Prime.image c p := by
  unfold Prime.image
  rw [Nonce.Shared.fill_safe _ _ _ (covered (p := p) (by omega))]

theorem store {p : Nat} (addr : (0x11afcc ≤ p ∧ p < 0x11afce) ∨ (0x11b800 ≤ p ∧ p < 0x11b900))
    (m : Bytes) (v : XSt) (b : UInt8) :
    ServiceResidentPacked.store (backing m v) p b = backing m (ServiceResidentPacked.store v p b) := by
  have safe : Safe (cell p) := covered (p := p) (by omega)
  simp only [ServiceResidentPacked.store, backing, XSt.setM, Nonce.Shared.fill_safe _ _ _ safe,
    Nonce.Shared.fill_upd _ _ safe]

#print axioms site
#print axioms load
#print axioms store
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
