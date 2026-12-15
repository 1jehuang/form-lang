import FormLang.Architecture.ServicePlatformFinalText
import FormLang.Architecture.BootSerialReturn

/-! Decode the DONE routine directly from live five-byte instruction windows. -/
namespace FormLang.Architecture.ServicePlatformDoneDecode
open Backend.X64 BootByteWalk ServiceLoader
open BootSerialReturn (rel8 rel32)

inductive Op where
  | esi (v : Nat)
  | ebx (v : Nat)
  | go (d : Int)
  | lods
  | test
  | jz (d : Int)
  | call (d : Int)
  | copy
  | out (port : Nat)
  | halt
  deriving DecidableEq

def decode (bs : List UInt8) : Option (Op × Nat) :=
  match bs.map UInt8.toNat with
  | 0xbe :: a :: b :: c :: d :: _ => some (.esi (a + 256*(b + 256*(c + 256*d))), 5)
  | 0xbb :: a :: b :: c :: d :: _ => some (.ebx (a + 256*(b + 256*(c + 256*d))), 5)
  | 0xeb :: d :: _ => some (.go (rel8 d), 2)
  | 0xac :: _ => some (.lods, 1)
  | 0x84 :: 0xc0 :: _ => some (.test, 2)
  | 0x74 :: d :: _ => some (.jz (rel8 d), 2)
  | 0xe8 :: a :: b :: c :: d :: _ => some (.call (rel32 a b c d), 5)
  | 0x89 :: 0xd8 :: _ => some (.copy, 2)
  | 0xe7 :: p :: _ => some (.out p, 2)
  | 0xf4 :: _ => some (.halt, 1)
  | _ => none

def fetch (m : Bytes) (pc : Nat) := decode (block m pc 5)

private theorem site {m : Bytes} (h : ServicePlatformFinalText.Linked m)
    {pc n : Nat} {op : Op} (bounds : 0x101044 ≤ pc ∧ pc+n ≤ 0x10106b ∧ n ≤ 5)
    (read : ∀ tail, decode (((Receipt.finishBytes.drop (pc - 0x101044)).take n) ++ tail) =
      some (op, n)) : fetch m pc = some (op, n) := by
  have cut : (block m pc 5).take n = (Receipt.finishBytes.drop (pc - 0x101044)).take n := by
    rw [← h.finish]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, block, List.length_ofFn]
      omega
    intro j _ _
    simp only [List.getElem_take, List.getElem_drop, block, List.getElem_ofFn]
    congr 1
    omega
  unfold fetch
  rw [← List.take_append_drop n (block m pc 5), cut]
  exact read _

theorem sites {m : Bytes} (h : ServicePlatformFinalText.Linked m) :
    fetch m 0x101044 = some (.esi 0x100d94, 5) ∧
    fetch m 0x101049 = some (.ebx 16, 5) ∧
    fetch m 0x10104e = some (.go 10, 2) ∧
    fetch m 0x101050 = some (.esi 0x100da4, 5) ∧
    fetch m 0x101055 = some (.ebx 17, 5) ∧
    fetch m 0x10105a = some (.lods, 1) ∧
    fetch m 0x10105b = some (.test, 2) ∧
    fetch m 0x10105d = some (.jz 7, 2) ∧
    fetch m 0x10105f = some (.call (-51), 5) ∧
    fetch m 0x101064 = some (.go (-12), 2) ∧
    fetch m 0x101066 = some (.copy, 2) ∧
    fetch m 0x101068 = some (.out 0xf4, 2) ∧
    fetch m 0x10106a = some (.halt, 1) := by
  repeat' apply And.intro
  all_goals exact site h (by decide) (fun _ => rfl)

#print axioms sites
end FormLang.Architecture.ServicePlatformDoneDecode
