import FormLang.Architecture.ServiceResidentEnrollPollPoint

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core}

set_option maxRecDepth 2048 in
private theorem counter (t : Text c.base.m.mem) (q : Field) (st d : Status)
    (i ax k : Nat) (f : Bool) :
    let v := (k+2^32-1)%2^32
    let z := v == 0
    run st d 2 (quiet q c i ax k f) =
      some (point c (if z then q.timeoutPC else q.sense) i ax v 0x3fd z f) := by
  have site : fetch c.base.m.mem q.decPC = some (.dec, 3) := by
    cases q with
    | mask => exact at_11e284 t
    | epoch => exact at_11e2e4 t
    | fuel => exact at_11e374 t
    | ready => exact at_11e334 t
    | echo => exact at_11e3c4 t
  refine fire site rfl (by cases q <;> decide) rfl ?_
  change run st d 1 (point c (q.decPC+3) i ax ((k+2^32-1)%2^32) 0x3fd
    (((k+2^32-1)%2^32) == 0) f) = _
  generalize (((k+2^32-1)%2^32) == 0) = z
  cases q
  case mask => refine fire (at_11e287 t) rfl (by decide) rfl ?_ <;> cases z <;> rfl
  case epoch => refine fire (at_11e2e7 t) rfl (by decide) rfl ?_ <;> cases z <;> rfl
  case fuel => refine fire (at_11e377 t) rfl (by decide) rfl ?_ <;> cases z <;> rfl
  case ready => refine fire (at_11e337 t) rfl (by decide) rfl ?_ <;> cases z <;> rfl
  case echo => refine fire (at_11e3c7 t) rfl (by decide) rfl ?_ <;> cases z <;> rfl

theorem dec (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax k : Nat) (f : Bool)
    (lo : 1 < k) (hi : k ≤ 1000000) :
    run st d 2 (quiet q c i ax k f) = some (reset q c i ax (k-1) f) := by
  have v : (k+2^32-1)%2^32 = k-1 := by omega
  have z : (k-1 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  rw [counter t, v, z]
  rfl

theorem timeout (t : Text c.base.m.mem) (q : Field) (st d : Status) (i ax : Nat) (f : Bool) :
    run st d 2 (quiet q c i ax 1 f) = some (point c q.timeoutPC i ax 0 0x3fd true f) :=
  counter t q st d i ax 1 f

#print axioms dec
#print axioms timeout

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
