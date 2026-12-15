import FormLang.Architecture.ServicePlatformInstallSource

namespace FormLang.Architecture.ServicePlatformInstallSpec
open BootByteWalk BootIDT ServicePlatformSnapshot

private def fields (d : Descriptor) (addr flags : Nat) : Prop :=
  d.low = addr%65536 ∧ d.selector = 8 ∧ d.attributes = flags ∧ d.middle = addr/65536%65536

private theorem installed (src : Nat → Nat) (t : Table) (v n : Nat) (lt : v < n) :
    fields (exceptions src 0x8e00 0x102000 t n (0x102000+16*v)) (src v) 0x8e00 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [exceptions, write]
    by_cases h : v = n
    · subst v
      rw [ite_eq_left rfl]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · rw [ite_eq_right (show 0x102000+16*v ≠ 0x102000+16*n by omega)]
      exact ih (by omega)

theorem spec (m : Bytes) (v : Nat) (vec : v ≤ 32 ∨ v = 128 ∨ v = 129) :
    let d := built (image m m) PairedImage.idtSetup (0x102000+16*v)
    let addr := if v < 32 then readLE m (0x100d14+4*v) 4 else if v = 32 then 0x100223
      else if v = 128 then 0x100229 else 0x100232
    d.low = addr%65536 ∧ d.selector = 8 ∧ d.attributes = (if v ≤ 32 then 0x8e00 else 0xee00) ∧
      d.middle = addr/65536%65536 := by
  let src := fun j => Sys.KBootPages.le (image m m) (0x1d14+4*j) 4
  have setup : ∃ t : Table, built (image m m) PairedImage.idtSetup =
      write (write (write (exceptions src 0x8e00 0x102000 t 32)
        0x102200 0x100223 0x8e00) 0x102800 0x100229 0xee00) 0x102810 0x100232 0xee00 := by
    exact ⟨_, rfl⟩
  obtain ⟨t, eq⟩ := setup
  rw [eq]
  by_cases lt : v < 32
  · simp only [write, ite_eq_right (show 0x102000+16*v ≠ 0x102810 by omega),
      ite_eq_right (show 0x102000+16*v ≠ 0x102800 by omega),
      ite_eq_right (show 0x102000+16*v ≠ 0x102200 by omega), ite_eq_left lt,
      ite_eq_left (Nat.le_of_lt lt), ServicePlatformInstallSource.source m v lt]
    exact installed src t v 32 lt
  · have h : v = 32 ∨ v = 128 ∨ v = 129 := by omega
    rcases h with rfl | rfl | rfl <;> exact ⟨rfl,rfl,rfl,rfl⟩

end FormLang.Architecture.ServicePlatformInstallSpec
