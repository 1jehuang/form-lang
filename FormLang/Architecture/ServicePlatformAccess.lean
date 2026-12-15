import FormLang.Architecture.ServiceSupervisor

namespace FormLang.Architecture.ServicePlatformAccess
open BootByteWalk

/-- Any byte walk preserves every aligned table word modulo A/D bits. -/
theorem same (m : Bytes) (v l f : Nat) (w u x : Bool) (g i : Nat) (hi : i < 512) :
    X86.Ni.Same (word (walkBytes v l (f*4096) w u x m).2.2 (g*4096 + 8*i))
      (word m (g*4096 + 8*i)) := by
  rw [← (walk_corresponds v l f w u x m _ (view m)).post g i hi, ← view m g i hi]
  exact BootCacheLive.walkL_same v l (f*4096) w u x _ (g*4096+i)

private theorem postOutside (m : Bytes) (t : Sys.KBootPages.Tenant) (v : Nat)
    (lo : v < 0x103000 ∨ 0x117000 ≤ v) : ServiceSupervisor.postRam m t v = m v := by
  unfold ServiceSupervisor.postRam
  let b := Sys.KBootPages.root t * 4096
  change access (access (access m b) (b + 4096)) (b + 8192) v = m v
  have bound : 0x103000 ≤ b ∧ b + 8192 < 0x117000 := by unfold b; cases t <;> decide
  simp only [access, mark, ite_eq_right (show v ≠ b + 8192 by omega),
    ite_eq_right (show v ≠ b + 4096 by omega), ite_eq_right (show v ≠ b by omega)]

/-- The three supervisor accesses are all above the low code region. -/
theorem text (m : Bytes) (t : Sys.KBootPages.Tenant) (v : Nat) (lo : v < 0x103000) :
    ServiceSupervisor.postRam m t v = m v := by
  exact postOutside m t v (.inl lo)

open Sys.KBootPages

def advance (m : Bytes) (e : Tenant × Nat) : Bytes :=
  (walkBytes e.2 3 (root e.1 * 4096) true true false m).2.2

def Valid (m : Bytes) := ∀ (t : Tenant) (l : Nat), l < 3 →
  X86.Ni.Same (word m (root t * 4096 + 4096*l)) (expected t l 0)

/-- Thread each walk's updated bytes into the next walk, even across tenant changes. -/
private theorem historyOutside {m : Bytes} (ok : Valid m) {es : List (Tenant × Nat)}
    (low : ∀ e ∈ es, e.2 < 2^21) :
    Valid (es.foldl advance m) ∧ ∀ v : Nat, (v < 0x103000 ∨ 0x117000 ≤ v) → es.foldl advance m v = m v := by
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
    exact postOutside m e.1 v hv

/-- Thread each walk's updated bytes into the next walk, even across tenant changes. -/
theorem history {m : Bytes} (ok : Valid m) {es : List (Tenant × Nat)}
    (low : ∀ e ∈ es, e.2 < 2^21) :
    Valid (es.foldl advance m) ∧ ∀ v : Nat, v < 0x103000 → es.foldl advance m v = m v := by
  obtain ⟨valid, frame⟩ := historyOutside ok low
  exact ⟨valid, fun v hv => frame v (.inl hv)⟩

/-- Walks alone preserve the fetched byte on either side of both root triples. -/
theorem fetch {m : Bytes} (ok : Valid m) {es : List (Tenant × Nat)}
    (low : ∀ e ∈ es, e.2 < 2^21) (t : Tenant) (v : Nat)
    (span : v < 0x103000 ∨ (0x117000 ≤ v ∧ v < 2^21)) :
    ∃ (L : X86.Leaf) (post : Bytes),
      walkBytes v 3 (root t * 4096) true true false (es.foldl advance m) = (some L,3,post) ∧
      L.frame + v % 4096 = v ∧ post (L.frame + v % 4096) = m v ∧
      ∀ s : X86.MSt, X86.fetchAllowed s L.u L.nx = decide (s.cpl ≠ 3) := by
  obtain ⟨valid, frame⟩ := historyOutside ok low
  have outside : v < 0x103000 ∨ 0x117000 ≤ v := span.imp_right And.left
  refine ⟨_, _, ServiceSupervisor.walk_same t v (by omega) (valid t), ?_, ?_, ?_⟩
  · change v / 4096 * 4096 + v % 4096 = v
    omega
  · change ServiceSupervisor.postRam _ t (v / 4096 * 4096 + v % 4096) = m v
    rw [show v / 4096 * 4096 + v % 4096 = v by omega, postOutside _ t v outside, frame v outside]
  · intro s; simp [X86.fetchAllowed]

end FormLang.Architecture.ServicePlatformAccess
