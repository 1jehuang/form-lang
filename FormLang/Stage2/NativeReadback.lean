import FormLang.Stage2.NativeLoader
import FormLang.Stage2.NativeEntry
import FormLang.Stage2.NativeMapping

/-! Extract payload cells from the serialized ELF. No predecoded list of
instructions is supplied to the loader. Reject partial words. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64

def read32 : List UInt8 → Option (List Nat)
  | [] => some []
  | a :: b :: c :: d :: bs => (read32 bs).map fun rest =>
    (a.toNat + 256*b.toNat + 65536*c.toNat + 16777216*d.toNat) :: rest
  | _ => none

private theorem read_cons (x : Nat) (bs : List UInt8) (h : x < 2^32) :
    read32 (le x 4 ++ bs) = (read32 bs).map (x :: ·) := by
  let byte (i : Nat) := ((x >>> i) % 256).toUInt8
  change read32 (byte 0 :: byte 8 :: byte 16 :: byte 24 :: bs) = _
  rw [read32]
  have eq : (byte 0).toNat + 256*(byte 8).toNat + 65536*(byte 16).toNat +
      16777216*(byte 24).toNat = x := by
    simp only [byte,UInt8.toNat_ofNat',Nat.shiftRight_eq_div_pow]
    omega
  rw [eq]

theorem read_words {ws : List Nat} (bound : ∀ w ∈ ws, w < 2^32) :
    read32 (words32 ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at bound
    change read32 (le x 4 ++ words32 xs) = _
    rw [read_cons _ _ bound.1,ih bound.2]; rfl

def payloadWords (file : List UInt8) : Option (List Nat) :=
  ((NativeLoader.load file).map fun img => img.segment.drop 0x4000).bind read32

theorem reload {C P} (ok : lowerA C = .ok P) (size : P.length * 4 ≤ 0xec000) :
    payloadWords (compilerImage P).data.toList = some (P.map RInstr.encode) := by
  rw [payloadWords,NativeLoader.compiler_payload P size,Option.bind_some]
  apply read_words
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  exact NativeWordBounds.lowerA_bound ok i hi

/-- Unconditional readback from actual Form execution on a concrete snapshot. -/
theorem cold_readback : ∃ P u c, lowerA seedCode = .ok P ∧
    FetchRun (initialForm selfText) seedCode.length u c ∧
    payloadWords (output u.mem) = some (P.map RInstr.encode) := by
  obtain ⟨P,u,c,ok,len,_,run,_,bytes⟩ := self_compile (initial_text selfText)
  exact ⟨P,u,c,ok,run,by rw [bytes]; exact reload ok (by rw [len]; decide)⟩

end FormLang.Stage2.NativeBootstrap
