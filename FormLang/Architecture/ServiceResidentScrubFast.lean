import FormLang.Architecture.ServiceResidentScrubAccess
import FormLang.Architecture.ServiceResidentReturn

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

/-- Construct once per history, outside the probe loop. Only the exact resident
store schedule admits the bytewise shortcut, including for straddling words.
Macro inlining exposes the test at `let rd := cached m ws` before the compiler
can eta-expand the definition into a three-argument function. -/
@[macro_inline] def cached (m : Bytes) (ws : List Nat) : Read :=
  if ws == three scalar then memory (fun a => if Written a then 0 else m a)
  else live m ws

theorem cached_live (m : Bytes) (ws : List Nat) : cached m ws = live m ws := by
  unfold cached
  split
  · next eq =>
      have checked := ServiceResidentWitnessElf.Return.wipeCode
      rw [eq_of_beq eq, ordered_writes checked, readback]
      exact congrArg memory (funext fun a => (ServiceResidentWipe.exact checked m a).symm)
  · rfl

#print axioms cached_live
end FormLang.Architecture.ServiceResidentWipe.Scrub
