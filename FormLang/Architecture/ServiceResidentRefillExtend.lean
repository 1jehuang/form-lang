import FormLang.Architecture.ServiceResidentRefillCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {ph : Phase} {ie : Bool}
variable {left : Nat} {view : Refusal.View} {q : S} {p : Notify.Phase} {res : Done.State}

/-- Retain the original consumed-prefix witness across the exact jump to
the second reader. In particular, IRQs are never consulted by the rest
of this packet or its possible teardown. -/
theorem extend (p : Permit.Accepted r h.enabled u w irq k s)
    (cut : Slice origin ie u w s j left res q) :
    Cut (h := h) r ie u w irq (k+j) left (.read res) ⟨q.reads,q.rx,q.sent,machine q⟩ := by
  obtain ⟨run,pc⟩ := p.cycle.execute ie
  obtain ⟨_,_,⟨view,old⟩,_⟩ := p.cycle.cut run
  have eq : ⟨s.reads,s.rx,s.sent,machine s⟩ = view := Option.some.inj old.seen
  subst view
  have status : a.first ≤ s.reads := old.status
  have rx : Echo.cursor a ≤ s.rx ∧ s.rx ≤ Echo.cursor a + 19 := old.rx
  obtain ⟨held,_,_,_,_,clean,_⟩ := cut.safe (start p)
  obtain ⟨lo,hi⟩ := cut.rx
  refine ⟨cut.seen, Nat.le_trans status cut.status.1,⟨Nat.le_trans rx.1 lo,show q.rx ≤ _ by omega⟩,
    ?_,clean,held,?_,cut.wipe,?_⟩
  · obtain ⟨m,le,out⟩ := old.sent
    exact ⟨m,le,cut.sent.trans out⟩
  · exact fun a away rx priv gp => (cut.memory a away).trans (old.exterior a rx priv gp)
  · intro u' w' g sr dr ir
    have init := prior (old.replay u' w' g
      (fun a l h => sr a l (Nat.lt_of_lt_of_le h cut.status.1))
      (fun a l h => dr a l (Nat.lt_of_lt_of_le h lo))
      (fun a l h => ir a l (Nat.lt_of_lt_of_le h cut.status.1)))
    rw [hand (s := s) pc] at init
    have next := cut.replay u' w' g (fun a l h => sr a (Nat.le_trans status l) h)
      (fun a l h => dr a (Nat.le_trans rx.1 l) h)
    exact append init (by rw [read_eq,next]; rfl)

#print axioms extend

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
