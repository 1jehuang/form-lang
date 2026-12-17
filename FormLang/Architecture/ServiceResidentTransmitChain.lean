import FormLang.Architecture.ServiceResidentTransmitField

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- The PC at the end of each complete field is already the first
instruction of the next one, with no jump or reset between fields. -/
inductive Chain : Nat → List Field → Nat → Prop where
  | nil (pc) : Chain pc [] pc
  | cons (w : Field) {ws pc} : Chain w.next ws pc → Chain w.start (w::ws) pc

theorem linked : Chain 0x11e848 fields 0x11ea31 :=
  .cons .nonce (.cons .number (.cons .owner (.cons .tag (.cons .value
    (.cons .epoch (.cons .fuel (.nil _)))))))

variable {v : XSt} {c : Core} {st : Status} {i j k : Nat} {ok : Bool}
  {ops : List Traffic.Op} {w : Field} {ws : List Field} {pc target : Nat}

private theorem charge (a : Traffic.Walk st i (Traffic.send (w.bytes v)) k true
    (Traffic.send (w.bytes v))) (b : Traffic.Walk st k (Traffic.send (bytes v ws)) j ok ops) :
    pulse st i j ok + over (w::ws) (Traffic.send (w.bytes v) ++ ops).length =
      w.setup+(pulse st i k true + w.extra * (Traffic.send (w.bytes v)).length) +
      (pulse st k j ok + over ws ops.length) := by
  have lo := (sent a).2.2.1
  have hi := (sent b).2.2.1
  have add := pulse_join (st := st) (by omega : i ≤ k) (by omega : k ≤ j)
    (ok := ok) (by intro e; rw [e] at hi; simp at hi; omega)
  rw [add, List.length_append, over]
  simp only [Traffic.send,List.length_map,Field.length, Nat.not_lt.mpr (Nat.le_add_right _ _),
    ↓reduceIte,Nat.add_sub_cancel_left]
  rw [show pulse st i k true = 8*(k-i) from rfl]
  omega

/-- Compose the field traces, stopping at the first failed poll. -/
theorem Chain.send (a : Chain pc ws target) (r : Ready v c) (arg : Args v c pc)
    (p : Traffic.Walk st i (Traffic.send (bytes v ws)) j ok ops) :
    ∃ b, At st (pulse st i j ok + over ws ops.length) c pc i b
      (if ok then target else 0x11e77c) j ∧ Delivered v c b ops ok target := by
  induction a generalizing c i ops with
  | nil pc =>
    cases p
    simp only [pulse,↓reduceIte,Nat.sub_self,over,Nat.mul_zero,Nat.zero_add]
    exact ⟨c,At.idle _ _ _ _,r,(List.append_nil _).symm,fun _ => arg⟩
  | @cons w ws target _ ih =>
    change Traffic.Walk st i (Traffic.send (w.bytes v ++ bytes v ws)) j ok ops at p
    rcases split p with ⟨bad,rfl,lt⟩ | ⟨k,ys,front,rest,rfl⟩
    · rw [Field.length] at lt
      obtain ⟨b,path,d⟩ := field w r arg bad
      rw [over,ite_eq_left lt,show pulse st i j false + (w.setup + w.extra*ops.length) =
        w.setup + (pulse st i j false + w.extra*ops.length) by omega]
      exact ⟨b,path,d.ready,d.sent,nofun⟩
    · obtain ⟨b,path,d⟩ := field w r arg front
      obtain ⟨u,more,f⟩ := ih d.ready (d.next rfl) rest
      rw [charge front rest]
      exact ⟨u,path.join more,d.append f⟩

#print axioms linked
#print axioms Chain.send

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
