import FormLang.Architecture.ServicePilotRestore

/-! Exact generated slices in the pilot. Offsets are specific to the pilot,
not the paired reference. ELF symbol mapping is checked separately. The ISA
contract and byte identity do not assert execution of the surrounding code. -/
namespace FormLang.Architecture.ServicePilotCode
open PairedProcedures

def locations : List (Nat × Role) :=
  [(0x1670,.dispatch),(0x16c0,.reset),(0x19030,.invoke)]

/-- CALL rel32 to 0x200030, INT 129, UD2. -/
def entry : ByteArray := ⟨#[0xe8,0x2b,0,0,0,0xcd,0x81,0x0f,0x0b]⟩

def check (b : ByteArray) :=
  b.extract 0x19000 0x19009 == entry && locations.all fun p =>
    PairedImage.matchesBlock b (p.1,expected p.2)

theorem linked {b : ByteArray} (ok : check b) {off r} (atSite : (off,r) ∈ locations) :
    ∃ bytes, emit r = .ok bytes ∧ bytes.size ≠ 0 ∧ b.extract off (off+bytes.size) = bytes := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  have h := ok.2 _ atSite
  rw [exact_bytes]
  cases e : expected r with
  | error msg => simp [PairedImage.matchesBlock,e] at h
  | ok bytes => exact ⟨bytes,rfl,by simpa [PairedImage.matchesBlock,e] using h⟩

theorem user {b : ByteArray} (ok : check b) :
    b.extract 0x19000 0x19009 = entry ∧
    ∃ bytes, emit .invoke = .ok bytes ∧ bytes.size ≠ 0 ∧
      b.extract 0x19030 (0x19030 + bytes.size) = bytes := by
  refine ⟨?_, linked ok (by simp [locations])⟩
  exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp ok).1

end FormLang.Architecture.ServicePilotCode
