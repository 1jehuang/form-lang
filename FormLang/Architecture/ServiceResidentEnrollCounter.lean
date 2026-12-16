import FormLang.Architecture.ServiceResidentEnrollPollPoint

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core}

private theorem branchAt (q : Field) (st d : Status) (i ax v : Nat) (z f : Bool)
    {pc w n : Nat} {back : Bool}
    (site : fetch c.base.m.mem pc = some (.je back n, w))
    (here : q.decPC + 3 = pc) (bounds : 0x11e265 ≤ pc ∧ pc < 0x11e428)
    (taken : jump (pc+w) back n = q.timeoutPC) (next : pc+w = q.sense) :
    Trail st d 1 (point c (q.decPC+3) i ax v 0x3fd z f)
      (point c (if z then q.timeoutPC else q.sense) i ax v 0x3fd z f) := by
  rw [here, ← taken, ← next]
  refine logStep site rfl bounds rfl trivial ?_
  cases z <;> rfl

private theorem counterBranch (t : Text c.base.m.mem) (q : Field) (st d : Status)
    (i ax v : Nat) (z f : Bool) :
    Trail st d 1 (point c (q.decPC+3) i ax v 0x3fd z f)
      (point c (if z then q.timeoutPC else q.sense) i ax v 0x3fd z f) := by
  cases q
  case mask => exact branchAt _ st d i ax v z f (at_11e287 t) rfl (by decide) (by decide) rfl
  case epoch => exact branchAt _ st d i ax v z f (at_11e2e7 t) rfl (by decide) (by decide) rfl
  case fuel => exact branchAt _ st d i ax v z f (at_11e377 t) rfl (by decide) (by decide) rfl
  case ready => exact branchAt _ st d i ax v z f (at_11e337 t) rfl (by decide) (by decide) rfl
  case echo => exact branchAt _ st d i ax v z f (at_11e3c7 t) rfl (by decide) (by decide) rfl

private theorem counter (t : Text c.base.m.mem) (q : Field) (st d : Status)
    (i ax k : Nat) (f : Bool) :
    let v := (k+2^32-1)%2^32
    let z := v == 0
    Trail st d 2 (quiet q c i ax k f)
      (point c (if z then q.timeoutPC else q.sense) i ax v 0x3fd z f) := by
  have site : fetch c.base.m.mem q.decPC = some (.dec, 3) := by
    cases q with
    | mask => exact at_11e284 t
    | epoch => exact at_11e2e4 t
    | fuel => exact at_11e374 t
    | ready => exact at_11e334 t
    | echo => exact at_11e3c4 t
  refine logStep site rfl (by cases q <;> decide) rfl trivial ?_
  exact counterBranch t q st d i ax ((k+2^32-1)%2^32) (((k+2^32-1)%2^32) == 0) f

theorem dec_trail (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax k : Nat) (f : Bool)
    (lo : 1 < k) (hi : k ≤ 1000000) :
    Trail st d 2 (quiet q c i ax k f) (reset q c i ax (k-1) f) := by
  have v : (k+2^32-1)%2^32 = k-1 := by omega
  have z : (k-1 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  have h := counter t q st d i ax k f
  dsimp only at h
  rw [v, z] at h
  exact h

theorem timeout_trail (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax : Nat) (f : Bool) :
    Trail st d 2 (quiet q c i ax 1 f) (point c q.timeoutPC i ax 0 0x3fd true f) :=
  counter t q st d i ax 1 f

theorem dec (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax k : Nat) (f : Bool)
    (lo : 1 < k) (hi : k ≤ 1000000) :
    run st d 2 (quiet q c i ax k f) = some (reset q c i ax (k-1) f) :=
  (dec_trail t q st d i ax k f lo hi).run

theorem timeout (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax : Nat) (f : Bool) :
    run st d 2 (quiet q c i ax 1 f) = some (point c q.timeoutPC i ax 0 0x3fd true f) :=
  (timeout_trail t q st d i ax f).run

#print axioms dec_trail
#print axioms timeout_trail
#print axioms dec
#print axioms timeout

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
