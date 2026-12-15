import FormLang.Architecture.ServiceResidentScrubMove
import FormLang.Architecture.ServiceResidentScrubRoute
import FormLang.Architecture.ServiceResidentScrubTail

/-! Successful linked readback. No lookup returns a value by virtue of the
intended result. The actual three spans must have been cleared before use. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {rd : Reader} {r : Regs} {ws : List Nat} {b : ByteArray}

def Matches (rd : Reader) (ws : List Nat) (s : Span) := ∀ p ∈ s.visits, rd ws p = some 0

theorem scanA (zero : r 0 = 0) (a : Matches rd ws ⟨0x600000,512⟩) :
    Path rd (core 0x11e04f r ws [])
      (core 0x11e05e (indexed r 0x601000 0) ws (spanRev 0x600000 512 [])) 515 :=
  compare (pc := 0x11e04f) [] zero at_11e04f at_11e054 at_11e059 at_11e05c
    (by decide) (by decide) a

theorem scanB (zero : r 0 = 0) (a : Matches rd ws ⟨0x107000,3072⟩) (ps : List Nat) :
    Path rd (core 0x11e05e r ws ps)
      (core 0x11e06d (indexed r 0x10d000 0) ws (spanRev 0x107000 3072 ps)) 3075 :=
  compare (pc := 0x11e05e) ps zero at_11e05e at_11e063 at_11e068 at_11e06b
    (by decide) (by decide) a

theorem scanC (zero : r 0 = 0) (a : Matches rd ws ⟨0x111000,6656⟩) (ps : List Nat) :
    Path rd (core 0x11e06d r ws ps)
      (core 0x11e07c (endRegs r) ws (spanRev 0x111000 6656 ps)) 6659 :=
  compare (pc := 0x11e06d) ps zero at_11e06d at_11e072 at_11e077 at_11e07a
    (by decide) (by decide) a

theorem comparisons (zero : r 0 = 0) (ok : ∀ s ∈ ranges, Matches rd ws s) :
    Path rd (core 0x11e04f r ws []) (core 0x11e083 (endRegs r) ws (three [])) 10250 := by
  have x := scanA zero (ok _ (by simp [ranges]))
  have y := scanB ((indexed_zero r 0x601000 0).trans zero) (ok _ (by simp [ranges]))
    (spanRev 0x600000 512 [])
  rw [indexed_eq] at y
  have z := scanC ((indexed_zero r 0x10d000 0).trans zero) (ok _ (by simp [ranges]))
    (spanRev 0x107000 3072 (spanRev 0x600000 512 []))
  rw [endRegs,indexed_eq] at z
  exact ((x.trans y).trans z).trans (.step at_11e07c rfl (.refl _))

theorem matches_live (h : check b) (m : Bytes) :
    ∀ s ∈ ranges, Matches (live m) (writes b).reverse s := by
  intro s hs p hp
  rw [readback]
  exact wiped h m s hs p hp

def scanStart (b : ByteArray) (r : Regs) (c : Bool) :=
  core 0x11e04f (endRegs (stage r (codeFor c))) (writes b).reverse []

def final (b : ByteArray) (r : Regs) (c : Bool) :=
  result b (endRegs (stage r (codeFor c))) (writes b).reverse (reads b).reverse

theorem prepare (h : check b) (rd : Reader) (r : Regs) (zf df ie c : Bool) :
    Path rd (start (entry c) r zf df ie) (scanStart b r c) 10254 := by
  have p := stores (r := stage r (codeFor c)) rd rfl
  rw [ordered_writes h] at p
  exact (entered rd r zf df ie c).trans p

theorem confirm (h : check b) (r : Regs) (c : Bool)
    (ok : ∀ s ∈ ranges, Matches rd (writes b).reverse s) :
    Path rd (scanStart b r c) (final b r c) 10267 := by
  have p := comparisons (r := endRegs (stage r (codeFor c))) rfl ok
  rw [ordered_reads h,endRegs,endRegs,indexed_eq] at p
  exact p.trans (tail h rd _ _ _)

theorem direct (h : check b) (m : Bytes) (r : Regs) (zf df ie c : Bool) :
    Path (live m) (start (entry c) r zf df ie) (final b r c) 20521 :=
  (prepare h (live m) r zf df ie c).trans (confirm h r c (matches_live h m))

def accepted (r : Regs) := (r 0 % 2^32 == 1)

def cost (c : Bool) := if c then 20524 else 20523

theorem returned (h : check b) (m : Bytes) (r : Regs) (zf df ie : Bool) :
    Path (live m) (start 0x1003da r zf df ie) (final b r (accepted r)) (cost (accepted r)) := by
  have bill (c : Bool) : cost c = (if c then 3 else 2) + 20521 := by cases c <;> rfl
  rw [bill]
  exact (routed (live m) r zf df ie).trans (direct h m r _ df ie _)

#print axioms comparisons
#print axioms prepare
#print axioms confirm
#print axioms direct
#print axioms returned
end FormLang.Architecture.ServiceResidentWipe.Scrub
