import FormLang.Architecture.ServicePlatformStepMemory

namespace FormLang.Architecture.ServicePlatformStepStore
open Backend.X64 BootByteWalk Sys.KBootPages
open ServicePlatformStepMemory ServicePlatformInitBytes ServicePlatformInitInput ServicePlatformInitABI

/-- Both projections retain the same table word, so the overlay keeps even the live A bit. -/
theorem kept {ram : Bytes} {x y : XSt} (f : Frame (input ram) x) (g : Frame (input ram) y)
    (m : Bytes) (t : Tenant) (l : Nat) (hl : l < 3) (i : Nat) (hi : i < 8) :
    store x y m (root t * 4096 + 4096*l + i) = m (root t * 4096 + 4096*l + i) := by
  let a := root t * 4096 + 4096*l
  have keep : Keep a := by
    unfold Keep a
    cases t <;> simp only [root] <;> omega
  have base : a + i - (a + i) % 8 = a := by unfold a; omega
  unfold store
  apply ite_eq_left
  change byte x (a + i) = byte y (a + i)
  rw [byte, byte, base, f a keep, g a keep]

theorem seed {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    Agrees (byte (input ram)) (input ram) :=
  ⟨ServicePlatformInitFetch.valid h (fun _ _ => rfl), fun _ _ => rfl⟩

theorem transfer {ram m : Bytes} {x y : XSt} (f : Frame (input ram) x) (g : Frame (input ram) y)
    (ok : Agrees m x) : Agrees (store x y m) y := by
  constructor
  · intro t l hl
    let a := root t * 4096 + 4096*l
    have interval (i n : Nat) (bound : i + n ≤ 8) :
        readLE (store x y m) (a+i) n = readLE m (a+i) n := by
      induction n generalizing i with
      | zero => rfl
      | succ n ih =>
        have same : store x y m (a+i) = m (a+i) := kept f g m t l hl i (by omega)
        rw [readLE, readLE, same, Nat.add_assoc a i 1, ih (i+1) (by omega)]
    have eq : word (store x y m) a = word m a := by
      unfold word
      simpa only [Nat.add_zero] using interval 0 8 (by decide)
    change X86.Ni.Same (word (store x y m) a) _
    rw [eq]
    exact ok.valid t l hl
  · intro a ha
    unfold store
    split
    · next h => exact (ok.outside a ha).trans h
    · rfl

end FormLang.Architecture.ServicePlatformStepStore
