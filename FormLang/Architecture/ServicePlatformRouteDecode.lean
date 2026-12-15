import FormLang.Architecture.ServicePlatformExitSerial

namespace FormLang.Architecture.ServicePlatformRouteDecode
open Backend.X64 Backend.X64ShippedAccept BootByteWalk

inductive Op where
  | cmp (base disp imm : Nat)
  | load (base disp : Nat)
  | je (d : Int)
  | jne (d : Int)
  | ja (d : Int)
  deriving DecidableEq

/-- Pinned trace guard encodings. MOV targets RSI. CMP immediates are nonnegative. -/
def decode : List Nat → Option (Op × Nat)
  | 0x48::0x81::0xbc::0x24::0x80::0x00::0x00::0x00::0x80::0x00::0x00::0x00::_ => some (.cmp 4 128 128, 12)
  | 0x74::0x7b::_ => some (.je 123, 2)
  | 0x48::0x81::0xbc::0x24::0x80::0x00::0x00::0x00::0x81::0x00::0x00::0x00::_ => some (.cmp 4 128 129, 12)
  | 0x75::0x4f::_ => some (.jne 79, 2)
  | 0x48::0x8b::0x73::0x18::_ => some (.load 3 24, 4)
  | 0x48::0x83::0x3e::0x01::_ => some (.cmp 6 0 1, 4)
  | 0x0f::0x87::0xa3::0x0c::0x00::0x00::_ => some (.ja 0xca3, 6)
  | 0x48::0x81::0x7e::0x08::0xff::0x00::0x00::0x00::_ => some (.cmp 6 8 255, 8)
  | 0x0f::0x87::0x95::0x0c::0x00::0x00::_ => some (.ja 0xc95, 6)
  | 0x48::0x83::0x3e::0x00::_ => some (.cmp 6 0 0, 4)
  | 0x75::0x0b::_ => some (.jne 11, 2)
  | 0x48::0x83::0x7e::0x08::0x00::_ => some (.cmp 6 8 0, 5)
  | 0x0f::0x85::0x84::0x0c::0x00::0x00::_ => some (.jne 0xc84, 6)
  | _ => none

def fetch (m : Bytes) (pc : Nat) :=
  if 0x100383 ≤ pc ∧ pc < 0x1003cc then
    decode ((BootSerialReturn.nats (ServiceLoader.block m 0x100383 138)).drop (pc-0x100383))
  else none

set_option maxRecDepth 4096

private theorem traceBlock {m} (h : ServicePlatformYieldText.Text m) :
    ServiceLoader.block m 0x100383 138 = Receipt.traceBytes := by
  have size : 0x191c2 ≤ staged.size := by
    have ok := staged_receipt
    simp only [Receipt.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  have link : staged.extract 0x1383 (0x1383+138) = ⟨Receipt.traceBytes.toArray⟩ := by
    exact Receipt.linked staged_receipt (off := 0x1383) (bs := Receipt.traceBytes) (by
      unfold Receipt.spans
      iterate 5 apply List.Mem.tail
      exact .head _)
  refine Eq.trans (b := (staged.extract 0x1383 (0x1383+138)).data.toList) ?_ ?_
  · apply ServiceLoader.block_eq (by omega)
    intro j hj
    rw [h _ (by omega) (by omega), show 0x100383+j-0xff000 = 0x1383+j by omega]
  · rw [link]

theorem sites {m} (h : ServicePlatformYieldText.Text m) :
    fetch m 0x100383 = some (.cmp 4 128 128, 12) ∧
    fetch m 0x10038f = some (.je 123, 2) ∧
    fetch m 0x100391 = some (.cmp 4 128 129, 12) ∧
    fetch m 0x10039d = some (.jne 79, 2) ∧
    fetch m 0x10039f = some (.load 3 24, 4) ∧
    fetch m 0x1003a3 = some (.cmp 6 0 1, 4) ∧
    fetch m 0x1003a7 = some (.ja 0xca3, 6) ∧
    fetch m 0x1003ad = some (.cmp 6 8 255, 8) ∧
    fetch m 0x1003b5 = some (.ja 0xc95, 6) ∧
    fetch m 0x1003bb = some (.cmp 6 0 0, 4) ∧
    fetch m 0x1003bf = some (.jne 11, 2) ∧
    fetch m 0x1003c1 = some (.cmp 6 8 0, 5) ∧
    fetch m 0x1003c6 = some (.jne 0xc84, 6) := by
  unfold fetch
  rw [traceBlock h]
  decide +kernel

#print axioms sites
end FormLang.Architecture.ServicePlatformRouteDecode
