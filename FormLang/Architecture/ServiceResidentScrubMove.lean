import FormLang.Architecture.ServiceResidentScrubRep
import FormLang.Architecture.ServiceResidentScrubAccess

/-! Each REP follows its own two immediate MOVs. One projection step is one
ordinary instruction or one iteration of a nonempty string instruction. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {rd : Reader} {r : Regs} {ws ps : List Nat} {pc a n : Nat}

theorem setup (rd : Reader) (r : Regs) (ws ps : List Nat)
    (dst : ∀ {m}, Text m → fetch m pc = some (.mov 7 a,5))
    (count : ∀ {m}, Text m → fetch m (pc+5) = some (.mov 1 n,5)) :
    Path rd (core pc r ws ps) (core (pc+10) (indexed r a n) ws ps) 2 :=
  .step (u := core (pc+5) (put r 7 a) ws ps) dst rfl (.step count rfl (.refl _))

theorem store (rd : Reader) (ws : List Nat) (zero : r 0 = 0)
    (dst : ∀ {m}, Text m → fetch m pc = some (.mov 7 a,5))
    (count : ∀ {m}, Text m → fetch m (pc+5) = some (.mov 1 n,5))
    (site : ∀ {m}, Text m → fetch m (pc+10) = some (.stos,3))
    (pos : 0 < n) (safe : a+8*n < 2^64) :
    Path rd (core pc r ws []) (core (pc+13) (indexed r (a+8*n) 0) (spanRev a n ws) []) (2+n) :=
  (setup rd r ws [] dst count).trans (repeat_ok false site zero pos safe (by simp))

theorem compare {d : Nat} (ps : List Nat) (zero : r 0 = 0)
    (dst : ∀ {m}, Text m → fetch m pc = some (.mov 7 a,5))
    (count : ∀ {m}, Text m → fetch m (pc+5) = some (.mov 1 n,5))
    (site : ∀ {m}, Text m → fetch m (pc+10) = some (.scas,3))
    (branch : ∀ {m}, Text m → fetch m (pc+13) = some (.jne d,2))
    (pos : 0 < n) (safe : a+8*n < 2^64)
    (ok : ∀ p ∈ (Span.mk a n).visits, rd ws p = some 0) :
    Path rd (core pc r ws ps) (core (pc+15) (indexed r (a+8*n) 0) ws (spanRev a n ps)) (2+n+1) := by
  have path := repeat_ok (pc := pc+10) (ps := ps) true site zero pos safe (fun _ => ok)
  exact ((setup rd r ws ps dst count).trans path).trans (.step branch rfl (.refl _))

def endRegs (r : Regs) := indexed r 0x11e000 0

theorem stores (rd : Reader) (zero : r 0 = 0) :
    Path rd (core 0x11e028 r scalar []) (core 0x11e04f (endRegs r) (three scalar) []) 10246 := by
  have x := store (pc := 0x11e028) rd scalar zero at_11e028 at_11e02d at_11e032 (by decide) (by decide)
  have y := store (pc := 0x11e035) rd (spanRev 0x600000 512 scalar)
    ((indexed_zero r 0x601000 0).trans zero) at_11e035 at_11e03a at_11e03f (by decide) (by decide)
  rw [indexed_eq] at y
  have z := store (pc := 0x11e042) rd (spanRev 0x107000 3072 (spanRev 0x600000 512 scalar))
    ((indexed_zero r 0x10d000 0).trans zero) at_11e042 at_11e047 at_11e04c (by decide) (by decide)
  rw [indexed_eq] at z
  exact (x.trans y).trans z

#print axioms store
#print axioms compare
#print axioms stores
end FormLang.Architecture.ServiceResidentWipe.Scrub
