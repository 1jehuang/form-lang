import FormLang.Architecture.ServicePlatformSnapshot
import FormLang.Architecture.ServicePlatformAccess

/-! Instruction-byte observations on the post-traffic RAM. Walks can switch
between the two roots and each starts on the preceding walk's output. This
models the walker, not interleaved stores, a CPU cache, or instruction issue. -/
namespace FormLang.Architecture.ServicePlatformFetch
open BootByteWalk ServicePlatform ServicePlatformAccess ServicePlatformSnapshot
open Sys.KBootPages Backend.X64ShippedAccept

/-- Every supervisor text or serial byte is available after any history of
low walks. The byte agrees both with the staged program and with the decoder
input for every possible choice of non-installed file bytes. -/
def Coverage (ram : Bytes) : Prop :=
  ∀ es : List (Tenant × Nat), (∀ e ∈ es, e.2 < 2^21) →
  ∀ (t : Tenant) (a : Nat), ServiceSupervisor.InCode a 1 →
    let v := 0xff000 + a
    ∃ (L : X86.Leaf) (post : Bytes),
      walkBytes v 3 (root t*4096) true true false (es.foldl advance ram) = (some L,3,post) ∧
      L.frame + v%4096 = v ∧ post (L.frame + v%4096) = staged[a]?.getD 0 ∧
      (∀ pad, (image ram pad)[a]?.getD 0 = post v) ∧
      ∀ s : X86.MSt, X86.fetchAllowed s L.u L.nx = decide (s.cpl ≠ 3)

theorem coverage {initial ram : Bytes} (h : Handoff initial ram) : Coverage ram := by
  intro es low t a ha v
  have ok : Valid ram := by
    intro i l hl
    rw [low_tables h i l hl]
    exact X86.Ni.Same.refl _
  obtain ⟨tab,keep⟩ := ServicePlatformAccess.history ok low
  unfold ServiceSupervisor.InCode at ha
  have lo : v < 0x103000 := by unfold v; omega
  have hw : Window a (a+1) := by unfold Window; omega
  have pa : physical a = v := by unfold physical v; rw [ite_eq_left (by omega)]
  have eq := (ServicePlatformAccess.text (es.foldl advance ram) t v lo).trans (keep v lo)
  refine ⟨_,_,ServiceSupervisor.walk_same t v (by omega) (tab t),?_,?_,?_,?_⟩
  · change v/4096*4096 + v%4096 = v
    omega
  · change ServiceSupervisor.postRam _ t (v/4096*4096 + v%4096) = _
    rw [show v/4096*4096 + v%4096 = v by omega, eq, ← pa]
    exact loaded h a hw
  · intro pad
    rw [read _ _ a hw,pa,eq]
  · intro s
    simp [X86.fetchAllowed]

#print axioms coverage
end FormLang.Architecture.ServicePlatformFetch
