import FormLang.Architecture.ServicePlatformStepMemory

namespace FormLang.Architecture.ServicePlatformStepRead
open BootByteWalk Sys.KBootPages ServicePlatformStepMemory ServicePlatformAccess ServiceSupervisor

/-- Fetch from the physical memory returned by the walk itself. -/
def read (t : Tenant) (v : Nat) (m : Bytes) : Option (UInt8 × Bytes) :=
  match walkBytes v 3 (root t * 4096) true true false m with
  | (some L, _, post) =>
    if !L.u && !L.nx then some (post (L.frame + v % 4096), post) else none
  | _ => none

/-- Walk each byte in order, retaining all previous accessed bits. -/
def gather (t : Tenant) (pc : Nat) (m : Bytes) (n : Nat) : Option (List UInt8 × Bytes) :=
  match n with
  | 0 => some ([], m)
  | k+1 => do
    let (b, next) ← read t pc m
    let (bs, post) ← gather t (pc+1) next k
    return (b :: bs, post)

private theorem unchanged (m : Bytes) (t : Tenant) (a : Nat) (h : Outside a) :
    postRam m t a = m a := by
  let b := root t * 4096
  change access (access (access m b) (b + 4096)) (b + 8192) a = m a
  simp only [access, mark, ite_eq_right (show a ≠ b + 8192 from h t 2 (by decide)),
    ite_eq_right (show a ≠ b + 4096 from h t 1 (by decide)),
    ite_eq_right (show a ≠ b by simpa only [b, Nat.mul_zero, Nat.add_zero] using h t 0 (by decide))]

private theorem outside {a : Nat} (h : a < 0x103000 ∨ 0x117000 ≤ a) : Outside a := by
  intro t l hl
  have bound : 0x103000 ≤ root t * 4096 ∧ root t * 4096 + 8192 < 0x117000 := by
    cases t <;> decide
  omega

/-- Exact physical memory after n low identity walks. -/
def afterReads (t : Tenant) (m : Bytes) (n : Nat) : Bytes :=
  match n with
  | 0 => m
  | k+1 => afterReads t (postRam m t) k

theorem windowExact {m : Bytes} (ok : Valid m) (t : Tenant) (pc n : Nat)
    (span : pc+n ≤ 0x103000 ∨ 0x117000 ≤ pc ∧ pc+n ≤ 2^21) :
    gather t pc m n = some (ServiceLoader.block m pc n, afterReads t m n) ∧
    Valid (afterReads t m n) ∧ ∀ a, Outside a → afterReads t m n a = m a := by
  induction n generalizing m pc with
  | zero => exact ⟨by simp [gather, ServiceLoader.block, afterReads], ok, fun _ _ => rfl⟩
  | succ n ih =>
    have low : pc < 2^21 := by omega
    have walk := walk_same t pc low (ok t)
    have valid : Valid (postRam m t) := by
      have h := (history ok (es := [(t, pc)]) (by simp [low])).1
      simpa only [List.foldl_cons, List.foldl_nil, ServicePlatformAccess.advance, walk] using h
    have first : read t pc m = some (m pc, postRam m t) := by
      rw [read, walk]
      change some (postRam m t (pc / 4096 * 4096 + pc % 4096), postRam m t) = _
      rw [show pc / 4096 * 4096 + pc % 4096 = pc by omega, unchanged m t pc (outside (by omega))]
    obtain ⟨rest, final, frame⟩ := ih valid (pc+1) (by omega)
    refine ⟨?_, final, fun a ha => (frame a ha).trans (unchanged m t a ha)⟩
    have block : ServiceLoader.block m pc (n+1) =
        m pc :: ServiceLoader.block (postRam m t) (pc+1) n := by
      simp only [ServiceLoader.block, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
      apply congrArg (List.cons (m pc))
      apply congrArg (@List.ofFn UInt8 n)
      funext i
      rw [unchanged m t _ (outside (by omega)), show pc + 1 + i.val = pc + (i.val + 1) by omega]
    simp [gather, first, rest, block, afterReads]

theorem window {m : Bytes} (ok : Valid m) (t : Tenant) (pc n : Nat)
    (span : pc+n ≤ 0x103000 ∨ 0x117000 ≤ pc ∧ pc+n ≤ 2^21) :
    ∃ post, gather t pc m n = some (ServiceLoader.block m pc n, post) ∧
      Valid post ∧ ∀ a, Outside a → post a = m a :=
  ⟨_, windowExact ok t pc n span⟩

end FormLang.Architecture.ServicePlatformStepRead
