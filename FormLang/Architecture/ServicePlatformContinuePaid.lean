import FormLang.Architecture.ServicePlatformSelected

namespace FormLang.Architecture.ServicePlatformContinuePaid
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)

def post (m : Bytes) := ServicePlatformRejoinFetch.post (ServicePlatformPeerEffect.finalRamAt true m) .b

/-- Outside covers the supervisor walk, not the last two text marks. -/
theorem frame (m : Bytes) (a : Nat) (outside : ServicePlatformStepMemory.Outside a)
    (tss : a < 0x1010c4 ∨ 0x1010cc ≤ a) (current : a < 0x101128 ∨ 0x101130 ≤ a) :
    a = 0x10f008 ∨ a = 0x110000 ∨ post m a = m a := by
  by_cases h : a = 0x10f008
  · exact .inl h
  right
  by_cases k : a = 0x110000
  · exact .inl k
  right
  have walk (n : Bytes) : ServicePlatformUserTextWalk.post n .b a = n a := by
    have r : a ≠ 0x10d000 := outside .b 0 (by decide)
    have s : a ≠ 0x10e000 := outside .b 1 (by decide)
    simp [ServicePlatformUserTextWalk.post, Sys.KBootPages.root, access, mark, r, s, h, k]
  rw [post, ServicePlatformRejoinFetch.post, walk, walk, walk, walk]
  exact ServicePlatformPeerEffect.frame_at true m a outside current tss

theorem counterexample : ServicePlatformStepMemory.Outside 0x110000 ∧
    0x101130 ≤ (0x110000 : Nat) ∧ post (fun _ => 0) 0x110000 ≠ 0 := by
  refine ⟨?_, by decide, by decide⟩
  intro t l hl
  cases t <;> simp only [Sys.KBootPages.root] <;> omega

private theorem away (m : Bytes) (a : Nat)
    (h : a < 0x1010c4 ∨ (0x107000 ≤ a ∧ a < 0x10d000) ∨ 0x111000 ≤ a) :
    post m a = m a := by
  have outside : ServicePlatformStepMemory.Outside a := by
    intro t l hl
    cases t <;> simp only [Sys.KBootPages.root] <;> omega
  exact ((frame m a outside (by omega) (by omega)).resolve_left (by omega)).resolve_left (by omega)

variable {ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}

theorem kept_at (_d : Delivered ram x v u s m gf a) (o : ServicePlatformSelected.Selected v a z) :
    let b := byte (output z)
    (∀ j, Sys.KBootPages.privateByte .a j → post b j = 0) ∧
    (∀ j, Sys.KBootPages.privateByte .b j → post b j = ServicePlatformShim.memory v j) ∧
    (∀ j, ¬ServicePlatform.reserved j → post b j = a.ram j) := by
  intro b
  refine ⟨fun j hj => (away b j ?_).trans (o.clean j hj),
    fun j hj => (away b j ?_).trans (o.peer j hj), ?_⟩
  · simp [Sys.KBootPages.privateByte, Sys.KBootPages.root] at hj
    omega
  · simp [Sys.KBootPages.privateByte, Sys.KBootPages.root] at hj
    omega
  · intro j hj
    unfold ServicePlatform.reserved at hj
    exact (away b j (by omega)).trans (o.off j (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Transport only B's admission. Finish belongs to the separate ledger. -/
theorem held_at (d : Delivered ram x v u s m gf a) (o : ServicePlatformSelected.Selected v a z) :
    let b := byte (output z)
    Sys.KBootQuota.Held (ServicePlatformIntQuota.view (post b)) true 1 false := by
  intro b
  have same (k : Nat)
      (key : k = 0x101008 ∨ (0x600238 ≤ k ∧ k < 0x600270)) : word (post b) k = word a.ram k := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    exact (away b j (by omega)).trans (o.off j (by omega) (by omega) (by omega) (by omega) (by omega))
  refine (d.safe.held true).move ⟨same (8*Sys.KBootQuota.saved true) (.inl rfl), ?_⟩
  intro k hk
  apply same
  right
  rw [show Sys.KBootQuota.addr true = 0xc0047 from rfl]
  omega

theorem kept (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    let b := byte (output z)
    (∀ j, Sys.KBootPages.privateByte .a j → post b j = 0) ∧
    (∀ j, Sys.KBootPages.privateByte .b j → post b j = ServicePlatformShim.memory v j) ∧
    (∀ j, ¬ServicePlatform.reserved j → post b j = a.ram j) :=
  kept_at d (ServicePlatformSelected.project d o)

theorem held (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    let b := byte (output z)
    Sys.KBootQuota.Held (ServicePlatformIntQuota.view (post b)) true 1 false :=
  held_at d (ServicePlatformSelected.project d o)

#print axioms frame
#print axioms counterexample
#print axioms kept_at
#print axioms held_at
#print axioms kept
#print axioms held
end FormLang.Architecture.ServicePlatformContinuePaid
