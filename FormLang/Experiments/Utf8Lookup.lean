import Std.Tactic.BVDecide

namespace FormLang.Utf8.Lookup

-- Nibble zero indexes the least significant byte of each packed table.
def prevHi : BitVec 128 := 0x610d0111808080800202020202020202
def prevLo : BitVec 128 := 0xe3e3ebe3e3e3e3e3e3e3e3a3838393d7
def currHi : BitVec 128 := 0x01010101babab6d60101010101010101

def fetch (table : BitVec 128) (i : BitVec 4) : BitVec 8 :=
  (table >>> (i ++ 0#3)).truncate 8

def flags (p c : BitVec 8) : BitVec 8 :=
  fetch prevHi (p.extractLsb' 4 4) &&& fetch prevLo (p.truncate 4) &&&
    fetch currHi (c.extractLsb' 4 4)

/-- Bits 0..6 report pair errors. Bit 7 indicates two continuations,
    to be XORed with an obligation from an earlier lead byte. -/
def pairRules (p c : BitVec 8) : BitVec 8 :=
  if c < 0x80 ∨ c ≥ 0xc0 then
    if p ≥ 0xc0 then 0x01 else 0 -- missing continuation
  else if p < 0x80 then 0x02 -- stray continuation
  else if p < 0xc0 then 0x80
  else if p < 0xc2 then 0x10 -- overlong two-byte sequence
  else if p = 0xe0 ∧ c < 0xa0 then 0x04 -- overlong three-byte sequence
  else if p = 0xed ∧ c ≥ 0xa0 then 0x08 -- surrogate
  else if p ≥ 0xf4 ∧ c ≥ 0x90 then 0x20 -- above U+10FFFF
  else if (p = 0xf0 ∨ p > 0xf4) ∧ c < 0x90 then 0x40 -- overlong or out of range
  else 0

theorem flags_eq_pairRules (p c : BitVec 8) : flags p c = pairRules p c := by
  unfold flags fetch prevHi prevLo currHi pairRules
  bv_decide

end FormLang.Utf8.Lookup
