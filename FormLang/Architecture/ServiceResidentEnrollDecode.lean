import FormLang.Architecture.ServiceResidentEnrollDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Only the linked encodings. Branch operands are displacements from the
next PC. Success includes a witness that all instruction bytes were read. -/
private def checked : (bs : List UInt8) → Option (Op × {k : Nat // 1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length})
  | 0x48::0x81::0xec::0x88::0x00::0x00::0x00::_ => some (.reserve, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x48::0x8d::0x7c::0x24::0x3c::_ => some (.address, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xb9::0x40::0x42::0x0f::0x00::_ => some (.limit, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x11::_ => some (.jmp false 17, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x1f::0x84::0x00::0x00::0x00::0x00::0x00::_ => some (.nop, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0xa8::0x01::_ => some (.testRx, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x1b::_ => some (.jne false 27, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x83::0xe9::0x01::_ => some (.dec, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x74::0x0a::_ => some (.je false 10, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xba::0xfd::0x03::0x00::0x00::_ => some (.statusPort, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xec::_ => some (.input, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0xa8::0x1e::_ => some (.testError, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0xed::_ => some (.je true 19, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x31::0xc9::_ => some (.clear, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x81::0xc4::0x88::0x00::0x00::0x00::_ => some (.release, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x89::0xc8::_ => some (.result, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xc3::_ => some (.ret, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x48::0x83::0xc7::0x01::_ => some (.bumpDi, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xba::0xf8::0x03::0x00::0x00::_ => some (.dataPort, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x88::0x47::0xff::_ => some (.storeDi, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x8d::0x44::0x24::0x3e::_ => some (.stopDi, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x39::0xc7::_ => some (.cmpDi, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0xbb::_ => some (.jne true 69, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0xb7::0x74::0x24::0x3c::_ => some (.mask, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x89::0x6c::0x24::0x60::_ => some (.saveBP, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x41::0xba::0x08::0xb8::0x11::0x00::_ => some (.rows, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x45::0x31::0xc9::_ => some (.index, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x66::0x85::0xf6::_ => some (.testMask, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x74::0x25::_ => some (.je false 37, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x44::0x0f::0xa3::0xce::_ => some (.bit, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x73::0x39::_ => some (.jae 57, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x4d::0x8d::0x42::0xf8::_ => some (.address8, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xeb::0x0a::_ => some (.jmp false 10, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x90::_ => some (.nop, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x75::0x61::_ => some (.jne false 97, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x48::0x8b::0x6c::0x24::0x60::_ => some (.loadBP, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xeb::0x99::_ => some (.jmp true 103, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x49::0x83::0xc3::0x01::_ => some (.bump11, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x41::0x88::0x43::0xff::_ => some (.store11, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x49::0x39::0xeb::_ => some (.cmp11, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x75::0x56::_ => some (.jne false 86, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x41::0x83::0xc1::0x01::_ => some (.next, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x49::0x83::0xc2::0x10::_ => some (.stride, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x41::0x83::0xf9::0x10::_ => some (.endRows, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x75::0xb3::_ => some (.jne true 77, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x41::0xb8::0xc8::0x07::0x10::0x00::_ => some (.ready, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xa8::0x20::_ => some (.testTx, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x75::0x5d::_ => some (.jne false 93, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x74::0xba::_ => some (.je true 70, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xeb::0xae::_ => some (.jmp true 82, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x49::0x83::0xc0::0x01::_ => some (.bump8, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x41::0x88::0x40::0xff::_ => some (.store8, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0x4d::0x89::0xd3::_ => some (.copy, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x4d::0x39::0xd0::_ => some (.cmp8, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x0f::0x85::0x79::0xff::0xff::0xff::_ => some (.jne true 135, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x49::0x8d::0x6a::0x08::_ => some (.end11, ⟨4, by decide, by decide, Nat.le_add_left 4 _⟩)
  | 0xeb::0x13::_ => some (.jmp false 19, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x66::0x0f::0x1f::0x44::0x00::0x00::_ => some (.nop, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x75::0x86::_ => some (.jne true 122, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0x76::0xff::0xff::0xff::_ => some (.je true 138, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x74::0xe9::_ => some (.je true 23, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0xe9::0x02::0xff::0xff::0xff::_ => some (.jmp true 254, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x41::0x0f::0xb6::0x40::0xff::_ => some (.load, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xee::_ => some (.output, ⟨1, by decide, by decide, Nat.le_add_left 1 _⟩)
  | 0x49::0x81::0xf8::0xcd::0x07::0x10::0x00::_ => some (.cmpReady, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x0f::0x85::0x74::0xff::0xff::0xff::_ => some (.jne true 140, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x41::0xb8::0x08::0xb4::0x11::0x00::_ => some (.echo, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x75::0x18::_ => some (.jne false 24, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x0f::0x84::0x26::0xff::0xff::0xff::_ => some (.je true 218, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0xe9::0x17::0xff::0xff::0xff::_ => some (.jmp true 233, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x49::0x81::0xf8::0x10::0xb4::0x11::0x00::_ => some (.cmpEcho, ⟨7, by decide, by decide, Nat.le_add_left 7 _⟩)
  | 0x75::0xbf::_ => some (.jne true 65, ⟨2, by decide, by decide, Nat.le_add_left 2 _⟩)
  | 0x4c::0x89::0x6c::0x24::0x70::_ => some (.save13, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x4c::0x89::0x74::0x24::0x78::_ => some (.save14, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x48::0x89::0x5c::0x24::0x58::_ => some (.save3, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xbb::0xfd::0x03::0x00::0x00::_ => some (.status3, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x4c::0x89::0x64::0x24::0x68::_ => some (.save12, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0x41::0xbc::0xf8::0x03::0x00::0x00::_ => some (.data12, ⟨6, by decide, by decide, Nat.le_add_left 6 _⟩)
  | 0x4c::0x89::0xbc::0x24::0x80::0x00::0x00::0x00::_ => some (.save15, ⟨8, by decide, by decide, Nat.le_add_left 8 _⟩)
  | 0x41::0x89::0xf7::_ => some (.pin, ⟨3, by decide, by decide, Nat.le_add_left 3 _⟩)
  | 0x48::0x8d::0x6c::0x24::0x3e::_ => some (.addrBP, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | 0xb9::0x01::0x00::0x00::0x00::_ => some (.flag, ⟨5, by decide, by decide, Nat.le_add_left 5 _⟩)
  | _ => none

def decode (bs : List UInt8) : Option (Op × Nat) :=
  (checked bs).map fun (op, k) => (op, k.val)

theorem decode_width {bs op k} (p : decode bs = some (op,k)) :
    1 ≤ k ∧ k ≤ 12 ∧ k ≤ bs.length := by
  unfold decode at p
  obtain ⟨⟨_, w⟩, _, h⟩ := Option.map_eq_some_iff.mp p
  cases h
  exact w.property

def fetch (m : Prime.Mem) (pc : Nat) := decode (ServiceLoader.block (Prime.image m) pc 12)

#print axioms decode_width

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
