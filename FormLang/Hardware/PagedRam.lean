import FormLang.X86
import FormLang.Hardware.MemoryAccess

/-! Frozen, walk-based data accesses below `X86.KBASE`. Each virtual byte uses
`walkFrom` on the same snapshot (including its paging-structure caches). The
resulting physical address indexes a separate byte RAM, not `MSt.mem`, which
holds model paging entries. No TLB hits, direct map, MMIO, A/D side effects,
concurrent remapping, instruction fetch, or hardware fault priority is claimed. -/
namespace FormLang.Hardware.PagedRam
open FormLang.X86 MemoryAccess

def writing : Access → Bool | .read => false | .write => true

def env (s : MSt) (limit : Nat) : Env where
  virtualLimit := KBASE
  physicalLimit := limit
  translate a := (walkFrom s a).1.map fun l =>
    ⟨l.frame + a % 4096, allowed s false l.w l.u l.pk, allowed s true l.w l.u l.pk, .ram⟩

/-- Both modeled bounds are exclusive. The virtual bound is checked before walking. -/
theorem check_result (s : MSt) (limit a : Nat) (k : Access) :
    check (env s limit) k a =
      if KBASE ≤ a then .error (.fault .virtualBounds a) else
      match (walkFrom s a).1 with
      | none => .error (.fault .unmapped a)
      | some l => if allowed s (writing k) l.w l.u l.pk then
          if limit ≤ l.frame + a % 4096 then .error (.fault .physicalBounds a)
          else .ok (l.frame + a % 4096)
        else .error (.fault .permission a) := by
  cases k <;> cases h : (walkFrom s a).1 with
  | none => simp [check, env, h]; split <;> rfl
  | some l =>
    simp [check, env, h, writing]; split <;> first | rfl | (split <;> simp_all <;> first | rfl | (split <;> rfl))

/-- On a TLB miss, the successful byte address agrees with the translation
component of xlate, subject only to the additional RAM bound. -/
theorem check_ok_iff_xlate (s : MSt) (limit a p : Nat) (k : Access)
    (low : a < KBASE) (miss : hitOk s a (writing k) = false) :
    check (env s limit) k a = .ok p ↔
      (xlate s a (writing k)).1 = some p ∧ p < limit := by
  rw [check_result]; simp only [Nat.not_le.mpr low, ite_false, xlate, miss, Bool.false_eq_true]
  cases h : (walkFrom s a).1 with
  | none => simp [xmiss, h]
  | some l =>
    cases hp : allowed s (writing k) l.w l.u l.pk <;> simp [xmiss, h, hp]
    split <;> simp_all <;> omega

/-- No contiguity assumption, even across page boundaries. -/
theorem resolve_ok_iff_xlate (s : MSt) (limit a n : Nat) (k : Access) (ps : List Nat)
    (low : ∀ i < n, a+i < KBASE) (miss : ∀ i < n, hitOk s (a+i) (writing k) = false) :
    resolve (env s limit) k a n = .ok ps ↔ ps.length = n ∧
      ∀ i (hi : i < ps.length), (xlate s (a+i) (writing k)).1 = some ps[i] ∧ ps[i] < limit := by
  rw [resolve_ok_iff]; constructor <;> rintro ⟨hl, hb⟩ <;> refine ⟨hl, fun i hi => ?_⟩
  · exact (check_ok_iff_xlate _ _ _ _ _ (low i (hl ▸ hi)) (miss i (hl ▸ hi))).mp (hb i hi)
  · exact (check_ok_iff_xlate _ _ _ _ _ (low i (hl ▸ hi)) (miss i (hl ▸ hi))).mpr (hb i hi)

end FormLang.Hardware.PagedRam
