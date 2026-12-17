import FormLang.Architecture.ServiceResidentNotifyOutcome
import FormLang.Architecture.ServiceResidentNotifyReturn
import FormLang.Architecture.ServiceResidentNotifyEdges
import FormLang.Architecture.ServiceResidentNotifyExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
/-- Only unsuccessful writes need to return and wipe. The failure jumps
directly to 0x11e450: there are nine, not eleven, pre-wipe instructions. -/
inductive Finish (origin y : XSt) (count : Nat) (st d : Status) (i r : Nat) (out : List UInt8) :
    Nat → Phase → Prop where
  | sent {j ops t} : Outcome origin y count st i r out j true ops t →
      Finish origin y count st d i r out (bill st i j true ops.length) (.send t)
  | refused {j ops t v} : Outcome origin y count st i r out j false ops t →
      Recovery origin st d t v → Finish origin y count st d i r out
        (bill st i j false ops.length+20532) (post (.scrub v (Done.last v false)))

variable {origin y : XSt} {count : Nat} {st d : Status} {i r k : Nat} {out : List UInt8} {b : Phase}

theorem Start.finish (p : Start origin y count) (st d : Status) (i r : Nat) (out : List UInt8) :
    ∃ k b, Finish origin y count st d i r out k b := by
  obtain ⟨j,ok,ops,t,h⟩ := p.total st i r out
  cases ok with
  | true => exact ⟨_,_,.sent h⟩
  | false =>
    obtain ⟨pc,cx⟩ := h.failure rfl
    obtain ⟨v,a⟩ := recover (h.base ▸ p.armed) h.sp pc cx st d
    exact ⟨_,_,.refused h a⟩

theorem Finish.execute (p : Finish origin y count st d i r out k b)
    (ie : Bool) (irq : Mask.Supply) :
    drive origin ie st d irq k (.send (entry y i r out)) = some b ∧ Final b := by
  have live (v : Bool) : target v (entry y i r out) = .send (entry y i r out) := rfl
  cases p with
  | sent h =>
    have pc := (h.success rfl).pc
    have run := drive_send h.path origin ie d irq
    rw [live,target,pc,ite_eq_right (by decide)] at run
    exact ⟨run,pc⟩
  | refused h a =>
    have run := drive_send h.path origin ie d irq
    rw [live,target,ite_eq_left (h.failure rfl).1] at run
    have finish := a.cleanup irq
    exact ⟨append run (drive_post (finish.terminal ie)),by
      change (Done.last _ false).out ≠ none
      rw [finish.out]; nofun⟩

#print axioms Finish
#print axioms Start.finish
#print axioms Finish.execute

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
