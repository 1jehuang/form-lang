import FormLang.Architecture.ServiceResidentSafety
import FormLang.Architecture.ServiceResidentScrubLinked
import FormLang.Architecture.ServiceResidentScrubExpired
import FormLang.Architecture.ServiceResidentScrubRestore

namespace FormLang.Architecture.ServiceResident.Cleanup
open Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWipe.Scrub (Linked Mapped Text Site direct_link expiration expired_ready)
open ServicePilotLiveDecode (bytes)
open ServicePilotTickSwitch (Tick)

/-- A modeled third tick branches from the paid handoff. The failure state
retains its debit. Only the restored byte-table view carries mapping evidence. -/
def TimedFor (post : Backend.X64.XSt → Nat → Bool → Nat → Prop)
    (mem : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat) (e : Entry) : Prop :=
  ∀ q, ServiceResidentCalls.work e = some q →
  ∃ x n s t fs y, Controller.Delivery mem f nonce n s t fs x e y (billed e) ∧
  ∃ c a z next o k, ∃ cl : Preemption.Template mem q c (f (e.number-1)) a z k next o,
    ServiceResidentStage.Handoff q (Admission.issue x e.frame.owner) c ∧
    Preemption.Reference mem q c (f (e.number-1)) a z k ∧ Protected nonce t e cl ∧
    ∀ b g : Tick, ∀ irr : Nat → Bool, irr 0 = true → ∀ i j l : Nat, i+j+l ≤ k →
    ∃ stop, Expired.Failure cl b g irr i j l stop ∧ Debit nonce t e stop ∧
      Linked stop 0x100629 false 20521 ∧
      post (ServicePilotRestoreRaw.raw stop c.m.mem) 0x100629 false 20521

def Timed (mem : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce : Nat) (e : Entry) : Prop :=
  TimedFor Mapped mem f nonce e

theorem Timed.lift {mem f nonce e} (h : Timed mem f nonce e)
    {post : Backend.X64.XSt → Nat → Bool → Nat → Prop}
    (push : ∀ {x pc c k}, Mapped x pc c k → post x pc c k) : TimedFor post mem f nonce e := by
  intro q work
  obtain ⟨x,n,s,t,fs,y,d,c,a,z,next,o,k,cl,hand,ref,prot,alt⟩ := h q work
  refine ⟨x,n,s,t,fs,y,d,c,a,z,next,o,k,cl,hand,ref,prot,?_⟩
  intro b g irr raised i j l le
  obtain ⟨stop,fail,debit,link,ok⟩ := alt b g irr raised i j l le
  exact ⟨stop,fail,debit,link,push ok⟩

theorem timed {mem f nonce n s t fs x e y}
    (d : Controller.Delivery mem f nonce n s t fs x e y (billed e))
    (txt : Text (bytes x)) : Timed mem f nonce e := by
  intro q eq
  have hi := (d.before.pending.rows e.frame (.head _)).owner
  obtain ⟨c,a,z,_,k,_,next,o,cl,hand,ref,prot,_⟩ := (paid_cut d hi eq).path
  refine ⟨x,n,s,t,fs,y,d,c,a,z,next,o,k,cl,hand,ref,prot,?_⟩
  have staged : Text (bytes c) := by
    apply txt.move
    intro p hp
    rcases hp with low | high
    · exact (hand.below p (by omega)).trans (Admission.frame x hi p (.inl (by omega)))
    · exact (hand.frame p (by omega) (.inr (by omega))).trans (Admission.frame x hi p (.inr (by omega)))
  intro b g irr raised i j l le
  obtain ⟨stop,fail,debit⟩ := prot.expire b g irr raised i j l le
  have stopped : Text (bytes stop) := by
    apply staged.move
    intro p hp
    exact (expiration fail p hp).trans (congrArg (fun w : Backend.X64.XSt => w.m.mem p) ref.fixed)
  refine ⟨stop,fail,debit,direct_link stopped,direct_link (stopped.move ?_),expired_ready fail _⟩
  intro p hp
  apply ServicePilotRestoreRaw.off
  unfold Site at hp
  unfold ServicePilotKeptMasked.Masked
  omega

#print axioms Timed.lift
#print axioms timed
end FormLang.Architecture.ServiceResident.Cleanup
