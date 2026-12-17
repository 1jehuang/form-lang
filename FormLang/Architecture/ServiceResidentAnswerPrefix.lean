import FormLang.Architecture.ServiceResidentAnswerFirst
import FormLang.Architecture.ServiceResidentAnswerBytes
import FormLang.Architecture.ServiceResidentAnswerStability

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
variable {b v : XSt} {e : Entry} {k : Nat} {u : S}

/-- Before the single sequence instruction, the whole memory equals a
packed prefix starting from the actual service return. Saturating subtraction
accounts for all checks, including zero-step bypasses. -/
theorem Publication.prefix_memory (p : Publication b e v)
    (r : run k (entry e.response b) = some u) (le : k ≤ delay e.response+680) :
    u.cpu.m.mem = partialRAM b e.frame.owner (k-delay e.response) := by
  by_cases h : k ≤ delay e.response
  · rw [Nat.sub_eq_zero_of_le h]
    exact p.before r h
  obtain ⟨a,z,head,m,_,loop,_⟩ := p.phases
  let j := k-delay e.response
  obtain ⟨w,left,_⟩ := loop.cut (show j ≤ 680 by unfold j; omega)
  have cut := (head.join left.trail).run
  rw [show delay e.response+j = k by unfold j; omega] at cut
  cases Option.some.inj (r.symm.trans cut)
  have eq := (left.out (b := b) m).1
  rw [Nat.zero_add] at eq
  exact eq

/-- The last cut is the only one at which the sequence word changes. -/
theorem Publication.sequence (p : Publication b e v)
    (r : run k (entry e.response b) = some u) :
    u.cpu.m.mem 0x11b400 = if k = delay e.response+681 then
      (b.m.mem 0x11b400+1) % 2^64 else b.m.mem 0x11b400 := by
  have le := (p.first k).1.mp (by rw [r]; exact nofun)
  split
  · rename_i eq
    subst k
    cases Option.some.inj (r.symm.trans p.path.run)
    change v.m.mem _ = _
    rw [p.memory, Controller.publish, Publish.increment,
      (ServiceResidentPacked.cleared b _ p.initial.small).keep.frame 0x11b400 (by decide)]
  · have q := p.prefix_memory r (by omega)
    exact held (y := u.cpu) q (by omega) p.initial.small _ (by decide)

#print axioms Publication.prefix_memory
#print axioms Publication.sequence

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
