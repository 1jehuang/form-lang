import FormLang.Architecture.ServiceResidentBurstDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Burst
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open BootCacheWalk (Ready)
open Sys.KBootPages (Tenant privateByte)
open X86 (MSt)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)

open X86 X86.Ni BootCacheLive ServicePilotDenied in
theorem walk {b : ByteArray} (m : Bytes) (cert : Sys.KBootPages.check b = true)
    (t : Tenant) (va : Nat) : ∀ l w u z p, l ≤ 3 → BootCacheLive.Tables b p →
      X86.walkL va l (ServicePilotDenied.tbase t l) w u z (merge m p) =
        walked m (X86.walkL va l (ServicePilotDenied.tbase t l) w u z p) := by
  intro l
  induction l with
  | zero =>
    intro w u z p hl _
    have h := table (entry_table t va 0 hl)
    rw [walkL, walkL, inside m p h]
    split <;> simp only [walked, update m p h]
  | succ l ih =>
    intro w u z p hl tables
    have h := table (entry_table t va (l+1) hl)
    rw [walkL, walkL, inside m p h]
    split
    · next pr =>
      dsimp only
      split
      · simp only [walked, update m p h]
      · next np =>
        rw [link cert tables t l (idx va (l+1)) (by omega) (Nat.mod_lt _ (by decide)) pr np,
          ← update m p h, ih _ _ _ _ (by omega)
            (tables_preserved tables (sameMem_upd _ _ _ (same_setA _)))]
        rfl
    · rfl

#print axioms walk

end FormLang.Architecture.ServiceResidentWitnessElf.Burst
