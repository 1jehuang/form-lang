import FormLang.Architecture.ServicePlatformPeer

namespace FormLang.Architecture.ServicePlatformSecondBytes
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformInitBytes (byte)
open ServicePlatformIntFreeze (Key)
open ServicePlatformPeerPaid renaming post → peerPost
open ServicePlatformFirst (afterFetch)

variable {ram x scratch gf retire B lsr o e w q} {p : ServiceRun.Pair staged B lsr}
  (r : ServicePlatformPeer.Resumed ram x scratch gf retire p o e w q)

include r in
/-- Neither delivery, dispatch, restore nor the two peer walks change any gate input. -/
theorem keep (a : Nat) (key : Key a) : peerPost (byte w) a = afterFetch o.ram a := by
  unfold Key at key
  have walk (n : Bytes) : ServicePlatformUserTextWalk.post n .b a = n a := by
    apply ServicePlatformPeerFetch.off
    change a < 0x10d000 ∨ 0x111000 ≤ a
    omega
  have outside : ServicePlatformStepMemory.Outside a := by
    intro t l _
    cases t <;> simp only [Sys.KBootPages.root] <;> omega
  rw [peerPost, walk, walk, ServicePlatformPeerEffect.frame _ _ outside (by omega) (by omega),
    r.selected.live.outside a (by unfold ServicePlatformYieldPaid.Outside; omega),
    r.selected.delivered.outside a (by omega)]

open ServicePlatformIntRead (idtr select sameRead)

include r in
theorem lookup :
    let m := peerPost (byte w)
    idtr m = PairedImage.idtr ∧
    ServicePlatformIntDescriptor.read m 0x102800 = ⟨0x229,8,0xee00,16,0⟩ ∧
    select m 128 = some 0x100229 ∧
    (∀ a, 0x100229 ≤ a → a < 0x100232 → m a = ram a) := by
  let m := peerPost (byte w)
  have live := r.selected.delivered.live
  have reg : idtr m = PairedImage.idtr := by
    refine Eq.trans ?_ live.idtr
    have bytes : (fun j : Fin 10 => m (0x1010ae+j.val)) =
        (fun j => afterFetch o.ram (0x1010ae+j.val)) := by
      funext j
      exact keep r _ (.inr (.inl ⟨by omega, by omega⟩))
    unfold idtr ServiceLoader.block
    rw [bytes]
  have desc := sameRead fun a lo hi => keep r a (.inr (.inr ⟨lo, hi⟩))
  refine ⟨reg, desc.trans live.descriptor, ?_, fun a lo hi =>
    (keep r a (.inl ⟨lo, hi⟩)).trans (live.code a lo hi)⟩
  change select m 128 = _
  rw [← live.target]
  unfold select BootIDT.select
  rw [reg, live.idtr, show Sys.KBootPages.le PairedImage.idtr 2 8 + 16*128 = 0x102800 by
    decide +kernel, desc]

#print axioms keep
#print axioms lookup
end FormLang.Architecture.ServicePlatformSecondBytes
