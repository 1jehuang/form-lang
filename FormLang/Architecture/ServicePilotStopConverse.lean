import FormLang.Architecture.ServicePilotWireStop

/-! The released prefix and the first failure in a refusal are determined by
the received bytes. In particular, the witness cannot change the paid prefix. -/
namespace FormLang.Architecture.ServicePilotStopConverse
open Sys.KServiceABI (Words)
open Sys.KServiceFraming (roundtrip)
open Sys.KServiceWindow (Window)
open ServicePilotWireWindow (Bytes peer framed)
open ServicePilotWireStop (Cut Reason Refused stop sound)

variable {n : Nat} {w : Words} {bs : Bytes} {c d : Cut}

private theorem terminal {why : Reason} (h : why.atEnd w bs) :
    stop (n+1) w bs = some ⟨[],why⟩ := by
  cases why with
  | short => rw [Reason.atEnd] at h; rw [stop,h]
  | oversized =>
    obtain ⟨_,frame⟩ := h
    rw [stop,frame]
  | missing p => rw [Reason.atEnd] at h; rw [stop,h]
  | wrong p e =>
    obtain ⟨⟨_,frame⟩,bad⟩ := h
    simp only [stop,frame,bad]

/-- Replay the acknowledged frames up to the refusal without assuming a parser result. -/
theorem recover (h : Refused n w bs c) (room : n ≤ w.slots.toNat)
    (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) : stop n w bs = some c := by
  induction n generalizing w bs c with
  | zero => exact False.elim (Nat.not_lt_zero _ h.1)
  | succ n ih =>
    obtain ⟨ps,why⟩ := c
    simp only [Refused] at h
    obtain ⟨bound,rs,u,tail,win,rfl,last⟩ := h
    cases win with
    | nil => exact terminal last
    | @cons _ p r t ps rs _ out ack rest =>
      have one : Window w [p] [(0,r)] t := .cons out ack (.nil _)
      obtain ⟨_,_,other,_,g,a,_⟩ := Sys.KServiceWindow.complete w [p]
        (by simp; omega) (by simp; omega) small
      obtain ⟨_,rfl⟩ := one.unique other
      simp only [List.length_cons,List.length_nil] at g a
      have eq : w.aSlots.toNat - 1 = t.aSlots.toNat := by omega
      have sub : Refused n t (peer t.aSlots.toNat ps ++ tail) ⟨ps,why⟩ :=
        ⟨Nat.lt_of_succ_lt_succ bound,rs,u,tail,rest,rfl,last⟩
      have found := ih sub (by omega) (by omega) (by omega)
      rw [peer,List.append_assoc,List.cons_append,eq,stop,framed,roundtrip]
      simp only [show t.aSlots.toNat.toUInt8 = t.aSlots.toUInt8 from rfl,ack,found]
      rfl

theorem unique (left : Refused n w bs c) (right : Refused n w bs d)
    (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) :
    c = d :=
  Option.some.inj ((recover left room credit small).symm.trans (recover right room credit small))

theorem iff_refused (room : n ≤ w.slots.toNat) (credit : n ≤ w.aSlots.toNat)
    (small : w.aSlots.toNat ≤ 256) : stop n w bs = some c ↔ Refused n w bs c :=
  ⟨fun ok => (sound ok room credit small).2,fun h => recover h room credit small⟩

#print axioms recover
#print axioms unique
#print axioms iff_refused

end FormLang.Architecture.ServicePilotStopConverse
