import FormLang.Architecture.ServiceResidentAnswerGuard
import FormLang.Architecture.ServiceResidentAnswerFrame
import FormLang.Architecture.ServiceResidentAnswerComposition
import FormLang.Architecture.ServiceResidentAnswerCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)
/-- The machine just before the nonce send. The post-state is the actual
instruction result, not a replacement with the abstract caller CPU. -/
structure Publication (b : XSt) (e : Entry) (v : XSt) : Prop where
  initial : Ready b e
  path : Trail e.frame.owner (delay e.response + 681) (entry e.response b) ⟨0x11e848,v⟩
  phases : ∃ a u : XSt,
    Trail e.frame.owner (delay e.response) (entry e.response b) ⟨0x11e80a,a⟩ ∧
    a.m.mem = b.m.mem ∧ encoded a e.response ∧
    Slice e.frame.owner 0 680 ⟨0x11e80a,a⟩ ⟨0x11e840,u⟩ ∧
    u.m.mem = (clear b e.frame.owner).m.mem ∧
    Trail e.frame.owner 1 ⟨0x11e840,u⟩ ⟨0x11e848,v⟩
  memory : v.m.mem = (Controller.publish b e.frame.owner).m.mem
  reply : encoded v e.response

variable {b v : XSt} {e : Entry}

theorem Publication.first (p : Publication b e v) (k : Nat) :
    (run k (entry e.response b) ≠ none ↔ k ≤ delay e.response + 681) ∧
    ((∃ t, run k (entry e.response b) = some t ∧ exit t.pc) ↔ k = delay e.response + 681) ∧
    ∀ t, run k (entry e.response b) = some t →
      Trail e.frame.owner k (entry e.response b) t ∧
      Trail e.frame.owner (delay e.response + 681-k) t ⟨0x11e848,v⟩ :=
  p.path.first (Or.inr rfl) k

theorem entry_cpu (r : Response) (b : XSt) : (entry r b).cpu = b := by cases r <;> rfl

theorem Publication.owner (p : Publication b e v) : v.r 5 = e.frame.owner := by
  have h := p.path.regs 5 (by decide) (by decide) (by decide) (by decide)
  rw [entry_cpu] at h
  exact h.trans p.initial.owner

theorem Publication.code (p : Publication b e v) : Code v.m.mem :=
  p.path.code p.initial.small (by rw [entry_cpu]; exact p.initial.code)

#print axioms Publication.first
#print axioms Publication.owner
#print axioms Publication.code

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
