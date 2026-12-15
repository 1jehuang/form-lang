import FormLang.Architecture.ServicePilotWireWindow

/-! The first incomplete or rejected exchange of a buffered pilot window.
A short input here means that no further byte arrived before cutoff, not
that a short host write is a protocol error. All supplied transfers through
that point (in particular every reply before an echo) are assumed complete.
No later frame is consumed after an oversized header or a bad echo. -/
namespace FormLang.Architecture.ServicePilotWireStop
open Sys.KServiceABI (Words)
open Sys.KServiceFraming (receive)
open Sys.KServiceWindow (Window Packet ready reply)
open Sys.KServiceAckWire (serial echo)
open ServicePilotWireWindow (Bytes peer loop split_iff)

inductive Reason where
  | short
  | oversized
  | missing (p : Packet)
  | wrong (p : Packet) (e : UInt8)

structure Cut where
  released : List Packet
  reason : Reason

/-- Only a complete final frame can have an outstanding reply. -/
def Reason.extra : Reason → List Packet
  | .missing p | .wrong p _ => [p]
  | _ => []

def Cut.paid (c : Cut) := c.released ++ c.reason.extra

private def prepend (p : Packet) (c : Cut) := {c with released := p :: c.released}

/-- Echo is checked against the mailbox itself. In particular a missing
last byte is distinct from missing the last byte of a request body. -/
def stop : Nat → Words → Bytes → Option Cut
  | 0, _, _ => none
  | n+1, w, bs =>
    match receive bs with
    | none => some ⟨[],.short⟩
    | some (.overflow,_) => some ⟨[],.oversized⟩
    | some (.packet body h,[]) => some ⟨[],.missing ⟨body,h⟩⟩
    | some (.packet body h,e :: rest) =>
      let p : Packet := ⟨body,h⟩
      match echo (ready w p) false e with
      | none => some ⟨[],.wrong p e⟩
      | some d => (stop n d.words rest).map (prepend p)

/-- No condition on the suffix after an oversized header or wrong echo. -/
def Reason.atEnd (w : Words) (bs : Bytes) : Reason → Prop
  | .short => receive bs = none
  | .oversized => ∃ rest, receive bs = some (.overflow,rest)
  | .missing p => receive bs = some (.packet p.val p.property,[])
  | .wrong p e => (∃ rest, receive bs = some (.packet p.val p.property,e :: rest)) ∧
      echo (ready w p) false e = none

/-- Every earlier echo succeeded and the exact remaining input fails at
this position. No need to guess the acknowledged prefix. -/
def Refused (n : Nat) (w : Words) (bs : Bytes) (c : Cut) : Prop :=
  c.released.length < n ∧ ∃ rs t tail, Window w c.released rs t ∧
    bs = peer w.aSlots.toNat c.released ++ tail ∧ c.reason.atEnd t tail

variable {n : Nat} {w : Words} {bs : Bytes} {c : Cut}

private theorem here {why : Reason} (h : why.atEnd w bs) :
    Refused (n+1) w bs ⟨[],why⟩ := ⟨Nat.zero_lt_succ _,_,w,bs,.nil _,rfl,h⟩

private def Agrees (n : Nat) (w : Words) (bs : Bytes) : Prop :=
  match stop n w bs with
  | none => (loop n w bs).isSome
  | some c => loop n w bs = none ∧ Refused n w bs c

private theorem step {p : Packet} {e : UInt8} {rest : Bytes}
    (frame : receive bs = some (.packet p.val p.property,e :: rest))
    (room : n+1 ≤ w.slots.toNat) (credit : n+1 ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256)
    (ih : ∀ (u : Words), n ≤ u.slots.toNat → n ≤ u.aSlots.toNat → u.aSlots.toNat ≤ 256 →
      Agrees n u rest) : Agrees (n+1) w bs := by
  obtain ⟨_,t,one,_,g,a,_⟩ := Sys.KServiceWindow.complete w [p] (by simp; omega) (by simp; omega) small
  cases one with
  | @cons _ _ r _ _ _ _ out ack tail =>
    cases tail
    simp only [List.length_cons,List.length_nil] at g a
    have parsed : ServicePilotWireWindow.split bs = some (p,e,rest) := by
      rw [ServicePilotWireWindow.split,frame]
    simp only [Agrees,stop,frame,loop,parsed,Option.bind_eq_bind,Option.bind,out]
    by_cases good : e = t.aSlots.toUInt8
    · subst e
      simp only [ack]
      have sub := ih t (by omega) (by omega) (by omega)
      unfold Agrees at sub
      cases h : stop n t rest with
      | none =>
        rw [h] at sub
        obtain ⟨d,ok⟩ := Option.isSome_iff_exists.mp sub
        rw [ok]; rfl
      | some c =>
        rw [h] at sub
        obtain ⟨bad,bound,rs,u,rem,win,src,last⟩ := sub
        rw [bad]
        have eq : w.aSlots.toNat - 1 = t.aSlots.toNat := by omega
        refine ⟨rfl, Nat.succ_lt_succ bound,_,_,rem,.cons out ack win,?_,last⟩
        simp only [prepend,peer,eq,split_iff.mp parsed,src,List.append_assoc,List.cons_append]
        rfl
    · have bad := Sys.KServiceWindow.binding out e
      rw [ite_eq_right good] at bad
      rw [bad]
      exact ⟨rfl,here (why := .wrong p e) ⟨⟨_,frame⟩,bad⟩⟩

private theorem agrees (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat)
    (small : w.aSlots.toNat ≤ 256) (bs : Bytes) : Agrees n w bs := by
  induction n generalizing w bs with
  | zero => rfl
  | succ n ih =>
    cases h : receive bs with
    | none =>
      rw [Agrees,stop,h,loop,ServicePilotWireWindow.split,h]
      exact ⟨rfl,here (why := .short) h⟩
    | some pair =>
      obtain ⟨input,rest⟩ := pair
      cases input with
      | overflow =>
        rw [Agrees,stop,h,loop,ServicePilotWireWindow.split,h]
        exact ⟨rfl,here (why := .oversized) ⟨_,h⟩⟩
      | packet body fit =>
        cases rest with
        | nil =>
          rw [Agrees,stop,h,loop,ServicePilotWireWindow.split,h]
          exact ⟨rfl,here (why := .missing ⟨body,fit⟩) h⟩
        | cons e rest =>
          exact step (p := ⟨body,fit⟩) h room credit small fun _ g a s => ih g a s rest

theorem sound (ok : stop n w bs = some c) (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat)
    (small : w.aSlots.toNat ≤ 256) : loop n w bs = none ∧ Refused n w bs c := by
  have result := agrees room credit small bs
  rw [Agrees,ok] at result
  exact result

theorem cutoff_iff (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat)
    (small : w.aSlots.toNat ≤ 256) (bs : Bytes) : (stop n w bs).isSome ↔ loop n w bs = none := by
  have result := agrees room credit small bs
  unfold Agrees at result
  cases h : stop n w bs <;> rw [h] at result
  · obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp result
    simp [ok]
  · exact iff_of_true rfl result.1

#print axioms sound
#print axioms cutoff_iff

end FormLang.Architecture.ServicePilotWireStop
