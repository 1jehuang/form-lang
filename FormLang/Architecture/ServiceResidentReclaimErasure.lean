import FormLang.Architecture.ServiceResidentReclaimIntermediate
import FormLang.Architecture.ServiceResidentReclaimSetUp
import FormLang.Architecture.ServiceResidentReclaimWrite
import FormLang.Architecture.ServiceResidentReclaimIncrement
import FormLang.Architecture.ServiceResidentReclaimUnwind

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServiceResidentReset (enter)
open Scrub.Low (byte)

private theorem turns {x : XSt} (h : Cursor x 0) (i : Nat) (hi : i ≤ 256) :
    ∃ z, Slice 16 11 x 11 z (11*i) ∧ Cursor z i := by
  induction i with
  | zero => exact ⟨_,.nil,h⟩
  | succ i ih =>
    obtain ⟨v,run,c⟩ := ih (by omega)
    obtain ⟨u,s,d⟩ := write c hi
    obtain ⟨z,t,e⟩ := increment d hi
    have go := s.join (by rw [show 16+11*i+4 = 20+11*i by omega]; exact t :
      Slice (16+11*i+4) 15 u 11 z 7)
    rw [Nat.mul_succ]
    exact ⟨z,run.join go,e⟩

/-- Every staging word is overwritten once in the lowered backend. -/
theorem segment {x : XSt} (h : Ready x) :
    ∃ w, Slice 5 0 (enter x) 28 w 2835 := by
  obtain ⟨v,a,c⟩ := setup h
  obtain ⟨u,b,d⟩ := turns c 256 (Nat.le_refl 256)
  obtain ⟨w,e⟩ := unwind d
  exact ⟨w,(a.join b).join e⟩

/-- A word is still the caller's until its store retires. No premise on
the initial word width or on the number of guest bytes staged. -/
theorem Reset.word {x y k v} (a : Reset x y) (p : drive k ⟨0x11e713,x⟩ = some v)
    {i : Nat} (hi : i < 256) :
    v.cpu.m.mem (address i) = if 20+11*i ≤ k then 0 else x.m.mem (address i) := by
  obtain ⟨_,s⟩ := segment a.pre
  exact a.intermediate s p hi

theorem Reset.byte_at {x y k v} (a : Reset x y) (p : drive k ⟨0x11e713,x⟩ = some v)
    {addr : Nat} (lo : 0x11b900 ≤ addr) (hi : addr < 0x11c100) :
    byte v.cpu addr = if 20+11*((addr-0x11b900)/8) ≤ k then 0 else byte x addr := by
  let i := (addr-0x11b900)/8
  have eq : cell addr = address i := by unfold cell address i; omega
  unfold byte
  rw [eq,a.word p (by unfold i; omega)]
  unfold i
  split <;> simp [Isa.getB]

/-- Uniform upper bound even for an initially dirty last word. -/
theorem Reset.cleared {x y k v} (a : Reset x y) (p : drive k ⟨0x11e713,x⟩ = some v)
    (last : 2825 ≤ k) : Clean v.cpu := by
  intro i hi
  rw [a.word p hi,ite_eq_left (by omega)]

/-- For a nonzero final word, no earlier cut is clean. This is a
conditional sharpness statement, not an assertion about guest reachability. -/
theorem Reset.last_dirty {x y k v} (a : Reset x y) (p : drive k ⟨0x11e713,x⟩ = some v)
    (dirty : x.m.mem (address 255) ≠ 0) : Clean v.cpu ↔ 2825 ≤ k := by
  refine ⟨fun clean => ?_, a.cleared p⟩
  have z := clean 255 (by decide)
  rw [a.word p (by decide : 255 < 256)] at z
  split at z
  · omega
  · exact (dirty z).elim

#print axioms Reset.last_dirty
#print axioms segment
#print axioms Reset.word
#print axioms Reset.byte_at
#print axioms Reset.cleared

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
