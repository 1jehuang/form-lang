import FormLang.Machine.Target
import FormLang.Stage2.NativeInputHandoff

namespace FormLang.Machine.RVCold
open Isa Stage2 Backend.Rv64 Stage2.NativeBootstrap Stage2.NativePhysical Stage2.NativeFetch
open Stage2.NativeTrapRun Stage2.NativeDecode Stage2.NativeMapping
open Stage2.Artifact (codes framed)
variable {rows file : ByteArray} {C : List Instr}

theorem fits (ok : Target.check rows file .rv64 = some C) : Fits file.data.toList := by
  have h := (RVScalar.accepted (C := C) (file := file) (Target.checked ok).2.2.2.2).1
  rw [ByteArray.size] at h
  unfold Fits DIGITS
  rw [List.length_drop, Array.length_toList]
  apply Nat.add_le_add_left
  omega

theorem preserved (ok : Target.check rows file .rv64 = some C) (m : NativePhysical.Bytes)
    {a d} (ha : Mapped a) (hd : d < 8) :
    place file.data.toList m (wordPA a+d) = m (wordPA a+d) := by
  apply place_outside (fits ok)
  have lo := (wordPA_bounds ha).1
  have : DIGITS ≤ DATA_PA := by decide
  omega

theorem reset {data packet m} (ok : Target.check rows file .rv64 = some C)
    (protocol : Artifact.input data = some packet)
    (same : readback m packet.length = packet) (clear : ClearedOutside m packet.length) :
    Corresponds (place file.data.toList m) (initialTarget (codes data)) :=
  place_corresponds (fits ok) (input_entry protocol same clear)

def ram (data : Artifact.Bytes) := snapshot (framed data)

theorem small (data : Artifact.Bytes) : ∀ x ∈ codes data, x < 2^64 := by
  intro x hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.lt_trans b.toNat_lt (by decide)

theorem cold (ok : Target.check rows file .rv64 = some C) (data : Artifact.Bytes) :
    Corresponds (place file.data.toList (ram data)) (initialTarget (codes data)) :=
  place_corresponds (fits ok) (injected_entry (framed_injected data) (small data))

/-- Scalar cold execution at any framed input, including reverse execution
    when the source is defined. -/
def Executes (C : List Instr) (file : ByteArray) (data : Artifact.Bytes) : Prop :=
    let text := codes data
    let m := ram data
    (∀ {u n}, RVPhysical.Run C Resource.memoryEnd 0 (initialForm text) C.length u n →
      ∃ v b, Observes u v b ∧
        ∀ counter, RVScalar.Stops file text m counter (start C C.length) v b n) ∧
    (RVBack.Defined C 0 (initialForm text) → ∀ {counter q v b n},
      RVScalar.Stops file text m counter q v b n →
      q = (start C C.length : Int) ∧ ∃ u,
        RVPhysical.Run C Resource.memoryEnd 0 (initialForm text) C.length u n ∧ Observes u v b)

/-- Canonical framed RAM needs no host-memory hypothesis. Only mapped cells
are observed, so the simulation itself needs no input length bound. -/
theorem rv64 (ok : Target.check rows file .rv64 = some C) (data : Artifact.Bytes) :
    Executes C file data :=
  Target.rv64 ok (small data) (cold ok data)

end FormLang.Machine.RVCold
