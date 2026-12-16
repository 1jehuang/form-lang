import FormLang.Architecture.ServiceResidentNonceExecute
import FormLang.Architecture.ServiceResidentNonceFrame
import FormLang.Architecture.ServiceResidentPrime

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Sys.KResident Backend.X64

/-- The boot image starts this cell at zero, so packed writes leave no high bits. -/
theorem live_word {ram cpu plan x p u st d i j ok c n v}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (r : Result (Prime.arrive x p) u st d i j ok c n v) (full : ok = true) :
    v.base.m.mem 0x11b408 = n := by
  have zero : x.m.mem 0x11b408 = 0 :=
    (boot.armed.high _ (by decide)).trans
      (ServiceResidentImage.bss resident_image ram _ 8 (by decide) (by decide))
  have init : (Prime.arrive x p).m.mem 0x11b408 = 0 := by
    have e := Option.some.inj (set.actual.symm.trans (Prime.setup boot).actual)
    change p.mem 0x11b408 = 0
    rw [e, Prime.outside x boot.armed.stack _ (by unfold Scheduler.GP; decide),
      (Return.call boot.armed.stack).2.2.2 _ (by decide),zero]
  refine (Nat.mod_eq_of_lt ?_).symm.trans (r.full full)
  rw [r.base]
  apply ServiceResidentPacked.write_word
  rw [init]
  decide

/-- Only the nonce is supplied by executed input. Other header fields remain projected. -/
theorem continued {ram cpu plan x p u st d i j ok c n v}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (r : Result (Prime.arrive x p) u st d i j ok c n v) (full : ok = true)
    {h : Header} (valid : h.Valid) (eq : h.nonce = n) :
    Controller.start x h = Prime.resumed x {p with mem := v.base.m.mem}
      {h with nonce := v.base.m.mem 0x11b408} := by
  rw [live_word boot set r full, ← eq, set.live valid]
  let z := fun m => BootBank.start {x with m := {x.m with mem := m}} h
  have same : (z p.mem).m.mem = (z v.base.m.mem).m.mem := by
    funext a
    by_cases ne : a = 0x11b408
    · subst a; rfl
    apply BootBank.start_congr
    rw [r.base, outside _ (by simp [putLE_length, Nat.min_le_right]) a ne]
    rfl
  have shape (m) : z m = {z m with m := {(z m).m with mem := (z m).m.mem}} := rfl
  change Prologue.spills (z p.mem) = Prologue.spills (z v.base.m.mem)
  rw [shape p.mem, same]
  rfl

#print axioms live_word
#print axioms continued
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
