import FormLang.Architecture.ServiceResidentAnswerCommon
import FormLang.Architecture.ServiceResidentAnswerNoChange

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

/-- At any visit to the IMUL the remaining cost is 681, independent of
RAX, RDX and the tag. The first-exit theorem thus fixes its unique time. -/
theorem Publication.arrival (p : Publication b e v) (r : run k (entry e.response b) = some u)
    (atPC : u.pc = 0x11e80a) : k = delay e.response := by
  cases u with
  | mk pc x =>
    change pc = _ at atPC
    subst pc
    obtain ⟨path,_⟩ := (p.first k).2.2 _ r
    have owner := path.regs 5 (by decide) (by decide) (by decide) (by decide)
    rw [entry_cpu] at owner
    have code := path.code p.initial.small (by rw [entry_cpu]; exact p.initial.code)
    obtain ⟨y,slots,t⟩ := common (x := x) (attached code) p.initial.small (owner.trans p.initial.owner)
    have mem : y.m.mem = (clear x e.frame.owner).m.mem :=
      (slots.out (b := x) rfl).1.trans full
    obtain ⟨w,last,_⟩ := serial t mem
    have final := path.join (slots.trail.join last)
    have eq := (p.first (k+(680+1))).2.1.mp ⟨_,final.run,Or.inr rfl⟩
    exact Nat.add_right_cancel eq

theorem Publication.before (p : Publication b e v) (r : run k (entry e.response b) = some u)
    (le : k ≤ delay e.response) : u.cpu.m.mem = b.m.mem := by
  have first : ∀ j, j < k → ∀ y, run j (entry e.response b) = some y → y.pc ≠ 0x11e80a := by
    intro j lt y ry pc
    have := p.arrival ry pc
    omega
  have text := attached p.initial.code
  cases eq : e.response <;> rw [eq] at first r le
  · have h := Nat.eq_zero_of_le_zero le
    subst k
    cases Option.some.inj r
    rfl
  · have h := Nat.eq_zero_of_le_zero le
    subst k
    cases Option.some.inj r
    rfl
  · exact guard_mem r text first
  · exact guard_mem r text first

#print axioms Publication.arrival
#print axioms Publication.before

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
