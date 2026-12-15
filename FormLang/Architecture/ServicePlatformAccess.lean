import FormLang.Architecture.ServiceSupervisor

namespace FormLang.Architecture.ServicePlatformAccess
open BootByteWalk

/-- Any byte walk preserves every aligned table word modulo A/D bits. -/
theorem same (m : Bytes) (v l f : Nat) (w u x : Bool) (g i : Nat) (hi : i < 512) :
    X86.Ni.Same (word (walkBytes v l (f*4096) w u x m).2.2 (g*4096 + 8*i))
      (word m (g*4096 + 8*i)) := by
  rw [← (walk_corresponds v l f w u x m _ (view m)).post g i hi, ← view m g i hi]
  exact BootCacheLive.walkL_same v l (f*4096) w u x _ (g*4096+i)

/-- The three supervisor accesses are all above the low code region. -/
theorem text (m : Bytes) (t : Sys.KBootPages.Tenant) (v : Nat) (lo : v < 0x103000) :
    ServiceSupervisor.postRam m t v = m v := by
  unfold ServiceSupervisor.postRam
  let b := Sys.KBootPages.root t * 4096
  change access (access (access m b) (b + 4096)) (b + 8192) v = m v
  have bound : 0x103000 ≤ b := by unfold b; cases t <;> decide
  simp only [access, mark, ite_eq_right (show v ≠ b + 8192 by omega),
    ite_eq_right (show v ≠ b + 4096 by omega), ite_eq_right (show v ≠ b by omega)]

open Sys.KBootPages

def advance (m : Bytes) (e : Tenant × Nat) : Bytes :=
  (walkBytes e.2 3 (root e.1 * 4096) true true false m).2.2

def Valid (m : Bytes) := ∀ (t : Tenant) (l : Nat), l < 3 →
  X86.Ni.Same (word m (root t * 4096 + 4096*l)) (expected t l 0)

/-- Thread each walk's updated bytes into the next walk, even across tenant changes. -/
theorem history {m : Bytes} (ok : Valid m) {es : List (Tenant × Nat)}
    (low : ∀ e ∈ es, e.2 < 2^21) :
    Valid (es.foldl advance m) ∧ ∀ v : Nat, v < 0x103000 → es.foldl advance m v = m v := by
  induction es generalizing m with
  | nil => exact ⟨ok, fun _ _ => rfl⟩
  | cons e es ih =>
    have next : Valid (advance m e) := by
      intro t l hl
      apply X86.Ni.Same.trans _ (ok t l hl)
      have h := same m e.2 3 (root e.1) true true false (root t + l) 0 (by decide)
      rw [show (root t + l)*4096 + 8*0 = root t * 4096 + 4096*l by omega] at h
      exact h
    obtain ⟨valid, frame⟩ := ih next (fun a ha => low a (List.mem_cons_of_mem _ ha))
    rw [List.foldl_cons]
    refine ⟨valid, ?_⟩
    intro v hv
    rw [frame v hv]
    rw [advance, ServiceSupervisor.walk_same e.1 e.2 (low e (by simp)) (ok e.1)]
    exact text m e.1 v hv

end FormLang.Architecture.ServicePlatformAccess
