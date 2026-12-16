import FormLang.Architecture.ServiceResidentFabricDefs
import FormLang.Architecture.ServiceResidentSharedStart

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

private theorem spill_safe {off : Nat} (lo : 0x58 ≤ off) (hi : off ≤ 0x80) :
    Safe ((0x11af90 + off) % 2^64) := by
  rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

theorem save_at {s : S} (h : s.sp = 0x11af90) {off : Nat} (lo : 0x58 ≤ off)
    (hi : off ≤ 0x80) (m : Bytes) (v : Nat) :
    save (overlay m s) off v = backing m (save s off v) := by
  simp only [save, overlay, backing, XSt.setM, h, Nonce.Shared.fill_upd _ _ (spill_safe lo hi)]

theorem read_at {s : S} (h : s.sp = 0x11af90) (m : Bytes) :
    (overlay m s).base.m.mem ((s.sp+0x60)%2^64) = s.base.m.mem ((s.sp+0x60)%2^64) := by
  rw [h]
  exact Nonce.Shared.fill_safe m s.base.m.mem _ (spill_safe (off := 0x60) (by decide) (by decide))

theorem mask_at {s : S} (h : s.sp = 0x11af90) (m : Bytes) :
    maskAt (overlay m s).base.m.mem ((s.sp+0x3c)%2^64) =
      maskAt s.base.m.mem ((s.sp+0x3c)%2^64) := by
  simp only [maskAt, overlay, backing, h, Nonce.Shared.image, blend]
  rw [ite_eq_left (by decide), ite_eq_left (by decide)]

theorem ret_at {s : S} (h : s.sp = 0x11b018) (m : Bytes) :
    (overlay m s).base.m.mem s.sp = s.base.m.mem s.sp := by
  rw [h]
  exact Nonce.Shared.fill_safe m s.base.m.mem 0x11b018 (by decide)

#print axioms save_at
#print axioms read_at
#print axioms mask_at
#print axioms ret_at
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
