import FormLang.RuntimeMemory
import FormLang.Hardware.MemoryAccess

/-! Memory obligations for the three 32-byte unaligned reads from an
8-qword profile row. Only six qwords are initialized in an active row.
No assumption that virtual neighbors are physically contiguous. -/
namespace FormLang.Levenshtein.WindowMemory
open FormLang.Runtime Hardware.MemoryAccess

def address (base : Nat) (key : UInt8) (stream : Fin 3) :=
  base + 64 * key.toNat + 8 * stream.val

/-- A row is active when its byte key lies in the measured interval.
    Only the first six words of those rows are promised initialized. -/
def ready (base lo hi addr : Nat) : Prop :=
  ∃ k : Nat, lo ≤ k ∧ k ≤ hi ∧ k < 256 ∧ base + 64*k ≤ addr ∧ addr < base + 64*k + 48

def profile (base token lo hi : Nat) : Memory.Region :=
  ⟨token, base, 256*64, true, true, false, false, ready base lo hi⟩

def attempt (base token lo hi : Nat) (key : UInt8) (stream : Fin 3) : Memory.Attempt :=
  ⟨profile base token lo hi, token, address base key stream, 32, 1, .read⟩

theorem read_valid {limit base token lo hi : Nat} {key : UInt8}
    (bounds : base + 256*64 ≤ limit) (active : lo ≤ key.toNat ∧ key.toNat ≤ hi)
    (stream : Fin 3) : Memory.Valid limit (attempt base token lo hi key stream) := by
  have hk : key.toNat < 256 := key.toBitVec.isLt
  simp only [Memory.Valid, attempt, profile, address]
  refine ⟨trivial, trivial, bounds, by decide, by decide, Nat.mod_one _, by omega, by omega, trivial, ?_⟩
  intro i h
  exact ⟨key.toNat,active.1,active.2,hk,by omega,by omega⟩

/-- A checked allocation and readable ordinary RAM mapping suffice for a
    completed read. This is conditional on the caller's real memory map. -/
theorem read_resolves {limit base token lo hi : Nat} {key : UInt8}
    (e : Env) (bounds : base + 256*64 ≤ limit)
    (active : lo ≤ key.toNat ∧ key.toNat ≤ hi) (stream : Fin 3)
    (physical : Nat → Nat)
    (mapped : ∀ a, ready base lo hi a → check e .read a = .ok (physical a)) :
    Memory.Valid limit (attempt base token lo hi key stream) ∧
    resolve e .read (address base key stream) 32 =
      .ok ((List.range 32).map fun i => physical (address base key stream + i)) := by
  have ok := read_valid (token := token) bounds active stream
  refine ⟨ok, (resolve_ok_iff ..).mpr ⟨by simp, ?_⟩⟩
  intro i h
  have hi' : i < 32 := by simpa using h
  simp only [List.getElem_map,List.getElem_range]
  exact mapped _ (ok.2.2.2.2.2.2.2.2.2 i hi')

/-- A 64-byte load in place of a 32-byte window would read uninitialized
    padding even when the row is active and inside the allocation. -/
theorem reject_full_row (base token lo hi limit : Nat) (key : UInt8) :
    ¬ Memory.Valid limit { attempt base token lo hi key 0 with width := 64 } := by
  intro h
  obtain ⟨k, _, _, _, before, after⟩ := h.2.2.2.2.2.2.2.2.2 48 (show 48 < 64 by decide)
  simp only [attempt, address, Fin.val_zero] at before after
  omega

end FormLang.Levenshtein.WindowMemory
