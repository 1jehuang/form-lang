import FormLang.Architecture.ServicePlatformAccess
import FormLang.Architecture.ServicePlatformInitBytes

/-! Low byte walks from a live startup snapshot, without instruction retirement. -/
namespace FormLang.Architecture.ServicePlatformInitFetch
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformAccess

def Read (x : XSt) (v : Nat) : Prop :=
  ∀ (es : List (Tenant × Nat)), (∀ e ∈ es, e.2 < 2^21) → ∀ t : Tenant,
    ∃ (L : X86.Leaf) (post : Bytes),
      walkBytes v 3 (root t * 4096) true true false
        (es.foldl advance (ServicePlatformInitBytes.byte x)) = (some L,3,post) ∧
      L.frame + v % 4096 = v ∧
      post (L.frame + v % 4096) = ServicePlatformInitBytes.byte x v ∧
      ServicePlatformInitBytes.byte x v = Backend.X64ShippedAccept.staged[v - 0xff000]?.getD 0 ∧
      ∀ s : X86.MSt, X86.fetchAllowed s L.u L.nx = decide (s.cpl ≠ 3)

variable {initial ram : Bytes} {x : XSt}

theorem valid (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x) :
    Valid (ServicePlatformInitBytes.byte x) := by
  intro t l hl
  let a := root t * 4096 + 4096*l
  have aligned : a % 4096 = 0 := by unfold a; omega
  have keep : ServicePlatformInitABI.Keep a := by
    unfold ServicePlatformInitABI.Keep a
    cases t <;> simp only [root] <;> omega
  have eq := (f a keep).trans (ServicePlatformInitWarm.first h a aligned)
  rw [ServicePlatformInitBytes.word_eq (by omega) eq, ServicePlatform.low_tables h t l hl]
  exact X86.Ni.Same.refl _

theorem read (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x) (v : Nat)
    (range : (0x100000 ≤ v ∧ v < 0x100db4) ∨ (0x117000 ≤ v ∧ v < 0x117c39) ∨
      (0x101010 ≤ v ∧ v < 0x10106b)) : Read x v := by
  intro es low t
  obtain ⟨L, post, walk, addr, value, perm⟩ :=
    ServicePlatformAccess.fetch (valid h f) low t v (by omega)
  refine ⟨L, post, walk, addr, value, ?_, perm⟩
  obtain ⟨live, staged⟩ := ServicePlatformInitBytes.loaded h f (v - 0xff000) (by omega)
  rw [show 0xff000 + (v - 0xff000) = v by omega] at live staged
  exact live.trans staged

end FormLang.Architecture.ServicePlatformInitFetch
