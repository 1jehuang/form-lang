import FormLang.Architecture.ServiceResidentSubmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

variable {st d : Status} {c : Core} {i cx : Nat}

private theorem branch {p off ax dx : Nat} {z f : Bool}
    (je : fetch c.base.m.mem p = some (.je true off, 6)) (u : site p) :
    Trail st d 1 (point c p i ax cx dx z f)
      (point c (if z then p+6-off else p+6) i ax cx dx z f) := by
  refine logStep je rfl u rfl True.intro ?_
  cases z <;> rfl

private theorem countdown {p off : Nat} (pos : 0 < c.si) (le : c.si ≤ 1000000)
    (dec : fetch c.base.m.mem p = some (.dec, 3))
    (je : fetch c.base.m.mem (p+3) = some (.je true off, 6))
    (s : site p) (u : site (p+3)) (back : p+3+6-off = 0x11e450) :
    At st d 2 c p i cx {c with si := c.si-1} (if c.si = 1 then 0x11e450 else p+3+6) i cx := by
  intro ax dx z f
  refine ⟨ax, dx, c.si-1 == 0, c.si%2^32 == 0, ?_⟩
  refine logStep dec rfl s rfl True.intro ?_
  change Trail st d 1 (point {c with si := (c.si+2^32-1)%2^32} (p+3) i ax cx dx
    ((c.si+2^32-1)%2^32 == 0) (c.si%2^32 == 0)) _
  have sub : (c.si+2^32-1)%2^32 = c.si-1 := by
    rw [show c.si+2^32-1 = c.si-1+2^32 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have zero : c.si-1 = 0 ↔ c.si = 1 := by omega
  rw [sub, ← back]
  have h := branch (st := st) (d := d) (c := {c with si := c.si-1}) (i := i)
    (ax := ax) (cx := cx) (dx := dx) (z := c.si-1 == 0) (f := c.si%2^32 == 0) je u
  simpa only [beq_iff_eq, zero] using h

theorem counter (a : Field) (t : Text c.base.m.mem) (pos : 0 < c.si) (le : c.si ≤ 1000000) :
    At st d 2 c (match a with | .low => 0x11e4f0 | .high => 0x11e79c | .payload => 0x11e7f0)
      i cx {c with si := c.si-1} (if c.si = 1 then 0x11e450 else a.poll) i cx := by
  cases a with
  | low =>
    exact countdown pos le (at_11e4f0 t) (at_11e4f3 t)
      (by unfold site; decide) (by unfold site; decide) rfl
  | high =>
    exact countdown pos le (at_11e79c t) (at_11e79f t)
      (by unfold site; decide) (by unfold site; decide) rfl
  | payload =>
    exact countdown pos le (at_11e7f0 t) (at_11e7f3 t)
      (by unfold site; decide) (by unfold site; decide) rfl

#print axioms counter

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
